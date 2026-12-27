(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem typing typing_inversion interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ControlExecution
  HostExecution StoreEffects MeteredCalls.
From Proof Require FrameExecution FunctionExecution StateAccess MemoryExecution.
Import ListNotations interpreter_func.EmptyHost.
Local Notation words := ControlTargets.words.
Local Notation word := GlobalValues.word.
Local Notation surround := MemoryExecution.surround.
Local Notation layout := MemoryExecution.layout.
Local Notation agrees := StateAccess.agrees.
Local Notation reduces := (reduce_trans (host_instance:=host_instance)).
Local Opaque Nat.pow Nat.modulo Nat.div.

(* Bindings depend only on static fields. Updating a global or growing
   a memory never changes the address or maximum used by a caller. *)
Definition links maxima env m owner gs (ms : list memory_type) :=
  (forall j g, nth_error gs j = Some g ->
    exists k tag mut, nth_error (global_refs (refs m)) j = Some (k,tag,mut) /\
      nth_error (inst_globs owner) j = Some k /\
      nth_error (MemoryExecution.declarations env) k = Some g) /\
  (ms <> [] -> exists i limit max,
    memory (refs m) = Some (i,max) /\ nth_error (inst_memory owner) 0 = Some i /\
    nth_error maxima i = Some (StateAccess.cap limit) /\
    nth_error (MemoryExecution.memory_limits env) i = Some (Integers.Byte.zero,limit)).

Definition ready s w m ref C :=
  links (map maximum (memories s)) (layout w) m (f_inst ref) (tc_global C) (tc_memory C).

Lemma global_slot s w m ref C j g :
  ready s w m ref C -> nth_error (tc_global C) j = Some g ->
  exists k, StateAccess.global_at m w ref j k g.
Proof.
  intros [slots _] hit. destruct (slots j g hit) as (k & tag & mut & slot & info).
  exists k. split; [now exists tag,mut|exact info].
Qed.

Lemma memory_slot s w m ref C :
  ready s w m ref C -> Forall valid (memories s) -> tc_memory C <> [] ->
  exists i mem limit,
    StateAccess.bound m ref i /\ nth_error (memories s) i = Some mem /\
    valid mem /\ maximum mem = StateAccess.cap limit /\
    nth_error (MemoryWrites.limits (s_mems w)) i = Some (Integers.Byte.zero,limit).
Proof.
  intros [_ lookup] good present.
  destruct (lookup present) as (i & limit & max & hit & address & found & info).
  rewrite nth_error_map in found. destruct (nth_error (memories s) i) as [mem|] eqn:slot;
    [|discriminate]. injection found as ceiling.
  exists i,mem,limit. split; [split; [now exists max|assumption]|].
  split; [exact slot|]. split; [|now split].
  apply Forall_forall with (x:=mem) in good; [assumption|exact (nth_error_In _ _ slot)].
Qed.

(* Signed packed loads are checked against Core in StateAccess.read.
   This fragment uses only unmodified WasmCert reductions. *)
Inductive item : nat -> list Byte.byte -> basic_instruction -> Prop :=
| get bs j : field_at bs j [] -> item 35 bs (BI_get_global j)
| put bs j : field_at bs j [] -> item 36 bs (BI_set_global j)
| size : item 63 [Byte.x00] BI_current_memory
| grow : item 64 [Byte.x00] BI_grow_memory
| load op bs align off t packed :
    argument bs align off -> access_at op (BI_load t packed) ->
    item op bs (BI_load t packed (N.of_nat align) (N.of_nat off))
| store_at op bs align off t packed :
    argument bs align off -> access_at op (BI_store t packed) ->
    item op bs (BI_store t packed (N.of_nat align) (N.of_nat off)).

Definition signed_load i :=
  match i with BI_load _ (Some (_,SX_S)) _ _ => true | _ => false end.

Definition enabled i :=
  match i with
  | BI_get_global _ | BI_set_global _ | BI_current_memory | BI_grow_memory => true
  | BI_load _ (Some (_,SX_S)) _ _ => false
  | BI_load _ _ _ _ | BI_store _ _ _ _ => true
  | _ => false
  end.

Definition access_instruction i := (enabled i || signed_load i)%bool.

Lemma classified op bs i :
  FunctionBridge.instruction op bs i -> access_instruction i = true -> item op bs i.
Proof.
  intros ins allowed. destruct ins; try discriminate; try solve [constructor].
  - match goal with r : row _ _ _ _ |- _ =>
      cbn [row seq combine In] in r;
      destruct r as [e|[e|[e|[e|[e|[]]]]]]; inversion e; subst; try discriminate; now constructor
    end.
  - match goal with r : access_at _ _ |- _ =>
      pose proof (in_combine_r _ _ _ _ r) as possible;
      cbn [StackTyping.accesses In] in possible;
      repeat destruct possible as [<-|possible]; try discriminate; try contradiction;
      constructor; assumption
    end.
  - match goal with r : FunctionBridge.numeric _ _ |- _ =>
      pose proof (in_combine_r _ _ _ _ r) as possible;
      assert (test : forallb (fun x => match x with Some j => negb (access_instruction j) | None => false end)
        StackTyping.instructions = true) by reflexivity;
      apply forallb_forall with (x:=Some i) in test; [|exact possible];
      cbn beta iota in test; now rewrite allowed in test
    end.
Qed.

Section Step.
Variable all : list instance.
Variable f : activation.
Variable s : store.
Variable w : store_record.
Variable ref : datatypes.frame.
Variable tail : list nat.

Local Notation at_body state caller n ls vs code rest :=
  (body_at state caller ref n ls (surround vs code rest)).

Definition effect i vs ts :=
  (exists state after us,
    agrees state after /\ layout after = layout w /\ output state = output s /\
    map typeof us = ts /\
    (forall prev, step_once all f prev s =
      More (continued f (words us ++ tail) (locals f)) prev state) /\
    forall caller n ls rest,
      reduces (at_body w caller n ls vs [i] rest)
        (at_body after caller n ls us [] rest)) \/
  ((forall prev, step_once all f prev s = Done (Err (Trap,s))) /\
    forall caller n ls rest,
      reduces (at_body w caller n ls vs [i] rest) (tt,w,caller,[AI_trap])).

Local Notation reduction args i after code :=
  (reduce (host_instance:=host_instance) tt w ref (to_e_list (map BI_const args ++ [i]))
    tt after ref code).

Lemma success i below args results state after :
  agrees state after -> layout after = layout w -> output state = output s ->
  (forall prev, step_once all f prev s =
    More (continued f (words results ++ (words below ++ tail)) (locals f)) prev state) ->
  reduction args i after (to_e_list (map BI_const results)) ->
  effect i (below ++ args) (map typeof below ++ map typeof results).
Proof.
  intros same layout_ok fixed move step.
  left. exists state,after,(below ++ results).
  do 3 (split; [assumption|]). split; [apply map_app|]. split.
  - now rewrite ControlTargets.words_app, <- app_assoc.
  - intros caller n ls rest. unfold MemoryExecution.surround.
    rewrite !map_app, <- !app_assoc.
    pose proof (single_step _ _ _ _ caller n ls below rest _ _ step) as lifted.
    unfold MemoryExecution.surround in lifted. rewrite <- app_assoc in lifted. exact lifted.
Qed.

Lemma failure i below args ts :
  (forall prev, step_once all f prev s = Done (Err (Trap,s))) ->
  reduction args i w [AI_trap] -> effect i (below ++ args) ts.
Proof.
  intros move step. right. split; [assumption|].
  intros caller n ls rest. unfold MemoryExecution.surround.
  rewrite map_app, <- app_assoc.
  rewrite (app_assoc (map BI_const args) [i] rest).
  apply (FunctionExecution.lift_trap caller n ls below rest _ _ (map BI_const args ++ [i])).
  now apply rt_step.
Qed.

Lemma read_value i below v :
  agrees s w ->
  (forall prev, step_once all f prev s =
    More (continued f (word v :: words below ++ tail) (locals f)) prev s) ->
  reduction [] i w [AI_basic (BI_const v)] ->
  effect i below (map typeof below ++ [typeof v]).
Proof.
  intros same move step. pose proof (success i below [] [v] s w same eq_refl eq_refl move step) as done.
  now rewrite app_nil_r in done.
Qed.

Lemma pop_word vs ts : map typeof vs = ts ++ [T_i32] ->
  exists before c, vs = before ++ [VAL_int32 c] /\ map typeof before = ts.
Proof.
  intros input. destruct (FrameExecution.split_types _ _ _ input) as
    (before & [|[] [|v extra]] & -> & same & typed); try discriminate. eauto.
Qed.

Theorem execute m C op bs i vs ts :
  agrees s w -> Forall valid (memories s) -> ready s w m ref C ->
  fetched all m f (op,bytes bs) -> item op bs i -> enabled i = true ->
  be_typing C [i] (Tf (map typeof vs) ts) -> operands f = words vs ++ tail ->
  effect i vs ts.
Proof.
  intros same healthy linked fetched ins allowed typed stack.
  destruct ins as [bs j index|bs j index| | |op bs align off t packed arg row|
    op bs align off t packed arg row].
  - destruct (Get_global_typing typed) as (t & hit & -> & _).
    destruct (nth_error (tc_global C) j) as [g|] eqn:decl; [|discriminate].
    injection hit as <-. destruct (global_slot _ _ _ _ _ _ _ linked decl) as [k slot].
    destruct (StateAccess.get all m f s w ref j k g bs same slot fetched index) as (v & <- & move & step).
    rewrite stack in move. exact (read_value _ _ _ same move step).
  - destruct (Set_global_typing typed) as ([mut t] & ty & decl & <- & mutable & input & _).
    destruct mut; try discriminate.
    destruct (FrameExecution.split_types _ _ _ input) as
      (below & [|v [|x extra]] & -> & <- & types); try discriminate.
    injection types as <-. destruct (global_slot _ _ _ _ _ _ _ linked decl) as [k slot].
    rewrite ControlTargets.words_app, <- app_assoc in stack.
    destruct (StateAccess.put all m f s w ref j k v _ (words below ++ tail) same slot fetched index stack)
      as (updated & stable & move & step).
    pose proof (success _ below [v] [] _ _ updated stable eq_refl move step) as done.
    now rewrite app_nil_r in done.
  - destruct (Current_memory_typing typed) as [present ->].
    destruct (memory_slot _ _ _ _ _ linked healthy present) as (i & mem & max & bound & slot & good & _).
    destruct (StateAccess.size _ _ _ _ _ _ _ _ _ same bound slot good fetched) as [move step].
    rewrite stack in move.
    exact (read_value _ _ (MemoryGrowth.size_value (N.of_nat (count mem))) same move step).
  - destruct (Grow_memory_typing typed) as (ts' & present & -> & input).
    destruct (pop_word _ _ input) as (below & c & -> & <-).
    destruct (memory_slot _ _ _ _ _ linked healthy present) as
      (i & mem & max & bound & slot & good & ceiling & info).
    rewrite ControlTargets.words_app, <- app_assoc in stack.
    destruct (StateAccess.growth _ _ _ _ _ _ _ _ _ _ c (words below ++ tail)
      same bound slot good ceiling info fetched stack) as
      (state & after & (updated & stable & _ & _ & fixed) & move & _ & _ & step).
    rewrite map_app.
    match type of step with
    | reduce _ _ _ _ _ _ _ [AI_basic (BI_const ?v)] =>
      assert (typeof v = T_i32) as type by (destruct (StateAccess.room _ _ _); reflexivity);
      change (effect BI_grow_memory (below ++ [VAL_int32 c]) (map typeof below ++ [T_i32])); rewrite <- type;
      exact (success BI_grow_memory below [VAL_int32 c] [v] _ _ updated stable fixed move step)
    end.
  - assert (unsigned : MemoryLoads.signed_load op = false).
    { rewrite (proj1 (proj2 (proj2 (MemoryLoads.load_shape _ _ _ row)))).
      destruct packed as [[tp []]|]; try discriminate; reflexivity. }
    destruct (Load_typing typed) as (base & input & -> & present & _).
    destruct (pop_word _ _ input) as (below & k & -> & <-).
    destruct (memory_slot _ _ _ _ _ linked healthy present) as (i & mem & max & bound & slot & _).
    rewrite ControlTargets.words_app, <- app_assoc in stack.
    pose proof (StateAccess.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ k (words below ++ tail)
      same bound slot fetched arg row stack) as load.
    cbn zeta in load. destruct (Nat.leb _ _) eqn:ok.
    + destruct load as (x & move & step & _ & _ & bits & raw).
      specialize (raw unsigned). subst x.
      rewrite <- bits in move.
      match type of step with
      | reduce _ _ _ _ _ _ _ [AI_basic (BI_const ?v)] =>
        assert (typeof v = t) as type by (destruct t; reflexivity);
        rewrite <- type at 2; exact (success _ below [VAL_int32 k] [v] _ _ same eq_refl eq_refl move step)
      end.
    + destruct load as [move step]. exact (failure _ below [VAL_int32 k] _ move step).
  - destruct (Store_typing typed) as (input & present & _).
    destruct (FrameExecution.split_types _ _ _ input) as
      (below & [|[k|k|k|k] [|v [|x extra]]] & -> & <- & types); try discriminate.
    injection types as <-.
    destruct (memory_slot _ _ _ _ _ linked healthy present) as (i & mem & max & bound & slot & _).
    rewrite ControlTargets.words_app, <- app_assoc in stack.
    assert (types_agree (typeof v) v = true) as agree by (destruct v; reflexivity).
    pose proof (StateAccess.write_memory all m f s w ref i mem op bs align off _ packed
      k v (words below ++ tail) same bound slot fetched arg row agree stack) as write.
    cbn zeta in write. destruct (Nat.leb _ _) eqn:ok.
    + destruct write as (state & after & (updated & stable & _ & _ & fixed) & move & step).
      rewrite <- (app_nil_r (map typeof below)).
      eapply (success _ below [VAL_int32 k;v] []); eassumption.
    + destruct write as [move step]. exact (failure _ below [VAL_int32 k;v] _ move step).
Qed.
End Step.

Print Assumptions execute.

(* Track actual bindings. The evaluator's fallback to slot zero on an
   absent binding is unreachable for these well-typed instructions. *)
Definition outside m s t :=
  (forall j, (forall max, memory (refs m) <> Some (j,max)) ->
    nth_error (memories t) j = nth_error (memories s) j) /\
  (forall j, (forall tag mut, ~ In (j,tag,mut) (global_refs (refs m))) ->
    nth_error (globals t) j = nth_error (globals s) j).

Lemma other_global (xs : list nat) i j x :
  j <> i -> nth_error (StoreViews.set xs i x) j = nth_error xs j.
Proof.
  revert i j. induction xs; intros [|i] [|j] diff; try contradiction; try reflexivity.
  cbn [StoreViews.set nth_error]. apply IHxs. congruence.
Qed.

Lemma memory_only all m f prev s g t op bs base w ref C :
  protects base s -> ready s w m ref C -> tc_memory C <> [] ->
  fetched all m f (op,bs) -> 40 <= op <= 64 ->
  step_once all f prev s = More g prev t -> outside m s t.
Proof.
  intros safe links present fetch range move.
  destruct (memory_slot _ _ _ _ _ links (sound _ _ safe) present) as
    (i & mem & max & [(limit & slot) _] & _).
  rewrite (StateAccess.memory_step _ _ _ _ _ _ _ fetch range) in move.
  destruct (access _ _ _ _ _) as [[store xs]|] eqn:ok; [|discriminate].
  injection move as _ ->.
  destruct (memory_effect _ _ _ _ _ _ _ _ safe ok) as (_ & fixed & _ & same).
  split; [|now rewrite fixed]. intros j apart. apply same.
  rewrite slot. cbn [slot_of fst]. intros ->. now apply (apart limit).
Qed.

Theorem isolation all m f prev s g t op bs i base w ref C ps ts :
  protects base s -> ready s w m ref C ->
  fetched all m f (op,bytes bs) -> item op bs i ->
  be_typing C [i] (Tf ps ts) -> step_once all f prev s = More g prev t ->
  outside m s t.
Proof.
  intros safe links fetch ins typed move.
  destruct ins as [bs j index|bs j index| | |op bs align off ty packed arg row|
    op bs align off ty packed arg row].
  - destruct fetch as [here (bodies & body & impl & at_body & item_at)].
    unfold step_once in move. rewrite here,impl,at_body,item_at in move.
    injection move as _ <-. unfold outside. auto.
  - destruct (Set_global_typing typed) as (gt & ty & decl & _).
    destruct (global_slot _ _ _ _ _ _ _ links decl) as (k & (tag & mut & slot) & _).
    destruct fetch as [here (bodies & body & impl & at_body & item_at)].
    unfold step_once in move. rewrite here,impl,at_body,item_at in move.
    unfold MeteredCalls.instruction,ordinary,MeteredCalls.global_step,
      StoreEffects.global_step,StoreViews.get_or in move.
    rewrite (proj1 (ControlTargets.decoded _ _ _ index)),(nth_error_nth _ _ _ slot) in move.
    injection move as _ <-. split; [reflexivity|]. intros n apart.
    apply other_global. intros ->. apply (apart tag mut). exact (nth_error_In _ _ slot).
  - exact (memory_only _ _ _ _ _ _ _ _ _ _ _ _ _ safe links
      (proj1 (Current_memory_typing typed)) fetch ltac:(lia) move).
  - destruct (Grow_memory_typing typed) as (_ & present & _).
    exact (memory_only _ _ _ _ _ _ _ _ _ _ _ _ _ safe links present fetch ltac:(lia) move).
  - destruct (Load_typing typed) as (_ & _ & _ & present & _).
    pose proof (StateAccess.load_number _ _ _ row).
    exact (memory_only _ _ _ _ _ _ _ _ _ _ _ _ _ safe links present fetch ltac:(lia) move).
  - destruct (Store_typing typed) as (_ & present & _).
    pose proof (proj1 (StateAccess.store_shape _ _ _ row)).
    exact (memory_only _ _ _ _ _ _ _ _ _ _ _ _ _ safe links present fetch ltac:(lia) move).
Qed.
