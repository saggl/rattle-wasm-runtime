(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith ZArith Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import ControlExecution FunctionExecution.
From Proof Require CallDispatch StateExecution FrameExecution CoreNumbers MemoryExecution
  MemoryLoads GlobalValues Instantiation.
Import ListNotations interpreter_func.EmptyHost.
Local Notation config := (unit * store_record * datatypes.frame * list administrative_instruction)%type.
Local Notation surround := MemoryExecution.surround.
Local Notation reduces := (reduce_trans (host_instance:=host_instance)).
Local Notation word := GlobalValues.word.

(* The pinned rules are used on their original configurations. A
   numerical discrepancy may only be handled by its explicit rule,
   never by choosing freely between the two answers. *)
Definition standard i := (FrameExecution.straight_line i || StateExecution.enabled i)%bool.
Local Notation signed_load := StateExecution.signed_load.

Lemma disjoint i :
  (CoreNumbers.enabled i || signed_load i)%bool = true -> standard i = false.
Proof.
  destruct i; try discriminate; try reflexivity.
  all: repeat match goal with
    | r : unop |- _ => destruct r
    | r : binop |- _ => destruct r
    | r : unop_f |- _ => destruct r
    | r : binop_i |- _ => destruct r
    | r : cvtop |- _ => destruct r
    | r : value_type |- _ => destruct r
    | r : option sx |- _ => destruct r as [[]|]
    | r : option (packed_type * sx) |- _ => destruct r as [[? []]|]
    end; try discriminate; reflexivity.
Qed.

Local Notation site s caller f n ls vs i rest :=
  (body_at s caller f n ls (surround vs [i] rest)).
Local Notation resumed s caller f n ls vs rest :=
  (body_at s caller f n ls (surround vs [] rest)).

(* Requiring an ordinary reduction for every suffix includes execution
   of the isolated instruction. An arbitrary multi-instruction reduction
   through the pending suffix cannot serve as its justification. *)
Inductive action (core : bool) : config -> config -> Prop :=
| instruction s caller f n ls vs i rest s' f' us :
    standard i = true ->
    (forall parent size labels tail, reduces (site s parent f size labels vs i tail)
      (resumed s' parent f' size labels us tail)) ->
    action core (site s caller f n ls vs i rest) (resumed s' caller f' n ls us rest)
| fault s caller f n ls vs i rest :
    standard i = true ->
    (forall parent size labels tail, reduces (site s parent f size labels vs i tail)
      (tt,s,parent,[AI_trap])) ->
    action core (site s caller f n ls vs i rest) (tt,s,caller,[AI_trap])
| control s caller n f ls code f' ls' code' :
    ControlExecution.control f ls code f' ls' code' ->
    action core (body_at s caller f n ls code) (body_at s caller f' n ls' code')
| jump s caller f n inner l outer stack vs rest :
    length vs = arity l ->
    action core
      (body_at s caller f n (inner ++ l :: outer) (branch_code stack vs (length inner) rest))
      (body_at s caller f n outer
        (surround (pending l) (map BI_const vs ++ continuation l) (suffix l)))
| exit s caller f ls stack vs rest :
    action core (body_at s caller f (length vs) ls (branch_code stack vs (length ls) rest))
      (tt,s,caller,v_to_e_list vs)
| early s caller f ls stack vs rest :
    action core (body_at s caller f (length vs) ls (surround stack (map BI_const vs ++ [BI_return]) rest))
      (tt,s,caller,v_to_e_list vs)
| finish s caller f vs :
    action core (Instantiation.active_body s caller f (length vs) (map BI_const vs))
      (tt,s,caller,v_to_e_list vs)
| propagate s caller f n ls below rest :
    action core (suspended caller n ls below rest (tt,s,f,[AI_trap])) (tt,s,caller,[AI_trap])
| enter s caller a owner args rs ts code :
    nth_error (s_funcs s) a = Some (FC_func_native owner (Tf (map typeof args) rs) ts code) ->
    action core (tt,s,caller,seq.cat (v_to_e_list args) [AI_invoke a])
      (Instantiation.active_body s caller (callee_frame owner args ts) (length rs) code)
| call s caller f n ls below rest args selector j a rs ts code owner :
    let closure := FC_func_native owner (Tf (map typeof args) rs) ts code in
    CallDispatch.resolves (MemoryExecution.layout s) f selector j a closure ->
    nth_error (s_funcs s) a = Some closure ->
    action core (body_at s caller f n ls (surround below (call_code args selector j) rest))
      (suspended caller n ls below rest
        (Instantiation.active_body s f (callee_frame owner args ts) (length rs) code))
| rejected s caller f n ls below rest args c j :
    CallDispatch.rejected (MemoryExecution.layout s) f c j ->
    action core (body_at s caller f n ls (surround below (call_code args (Some c) j) rest))
      (tt,s,caller,[AI_trap])
| nested caller n ls below rest x y :
    action core x y ->
    action core (suspended caller n ls below rest x) (suspended caller n ls below rest y)
| numeric s caller f n ls below args i rest out :
    core = true -> CoreNumbers.calculation i args out ->
    action core (site s caller f n ls (below ++ args) i rest)
      (match out with
       | Some v => resumed s caller f n ls (below ++ [v]) rest
       | None => (tt,s,caller,[AI_trap])
       end)
| extend s caller f n ls below k t tp align off rest raw x :
    core = true ->
    let i := BI_load t (Some (tp,SX_S)) align off in
    reduce (host_instance:=host_instance) tt s f
      [AI_basic (BI_const (VAL_int32 k)); AI_basic i] tt s f [AI_basic (BI_const raw)] ->
    Z.of_nat x = MemoryLoads.core_load (tp_length tp) (8 * t_length t) true (word raw) ->
    action core (site s caller f n ls (below ++ [VAL_int32 k]) i rest)
      (resumed s caller f n ls (below ++ [MemoryLoads.of_word t x]) rest)
| invalid_address s caller f n ls below k t tp align off rest :
    core = true ->
    let i := BI_load t (Some (tp,SX_S)) align off in
    reduce (host_instance:=host_instance) tt s f
      [AI_basic (BI_const (VAL_int32 k)); AI_basic i] tt s f [AI_trap] ->
    action core (site s caller f n ls (below ++ [VAL_int32 k]) i rest)
      (tt,s,caller,[AI_trap]).

Definition path core := clos_refl_trans _ (action core).

Lemma lift core caller n ls below rest x y :
  path core x y ->
  path core (suspended caller n ls below rest x) (suspended caller n ls below rest y).
Proof.
  intros steps. induction steps; [now apply rt_step,nested|apply rt_refl|eapply rt_trans; eassumption].
Qed.
Lemma dispatch_trap (u : store_record) caller ref n ls below rest args c j :
  CallDispatch.rejected (MemoryExecution.layout u) ref c j ->
  reduces (body_at u caller ref n ls
    (surround below (FunctionExecution.call_code args (Some c) j) rest))
    (tt,u,caller,[AI_trap]).
Proof.
  intros bad. unfold FunctionExecution.call_code, MemoryExecution.surround.
  rewrite app_nil_r, <- app_assoc.
  replace (map BI_const below ++ map BI_const args ++ CallDispatch.call_instruction (Some c) j ++ rest)
    with (surround (below ++ args) (CallDispatch.call_instruction (Some c) j) rest)
    by (unfold MemoryExecution.surround; now rewrite map_app, <- app_assoc).
  apply FunctionExecution.lift_trap. apply rt_step. exact (CallDispatch.rejected_step _ _ _ _ bad).
Qed.

Lemma dispatch_step (u : store_record) caller ref n ls below rest args selector j a results ts instrs owner :
  let closure := FC_func_native owner (Tf (map typeof args) results) ts instrs in
  CallDispatch.resolves (MemoryExecution.layout u) ref selector j a closure ->
  nth_error (s_funcs u) a = Some closure ->
  reduces (body_at u caller ref n ls (surround below (FunctionExecution.call_code args selector j) rest))
    (FunctionExecution.suspended caller n ls below rest
      (Instantiation.active_body u ref (FunctionExecution.callee_frame owner args ts) (length results) instrs)).
Proof.
  intros closure resolved found.
  unfold body_at. rewrite <- MemoryExecution.surround_code.
  apply (FunctionExecution.lift_steps caller n ls below rest
    (tt,u,ref,to_e_list (FunctionExecution.call_code args selector j))).
  eapply FunctionExecution.call_steps; [exact resolved|exact found|apply rt_refl].
Qed.

Lemma pinned x y : action false x y -> reduces x y.
Proof.
  intros one. induction one; try discriminate.
  - apply H0.
  - apply H0.
  - now apply control_step.
  - now apply branch_step.
  - apply branch_exit.
  - apply explicit_return.
  - apply finish_body.
  - apply unwind.
  - now apply Instantiation.enter_function.
  - eapply dispatch_step; eassumption.
  - now apply dispatch_trap.
  - now apply lift_steps.
Qed.

Theorem replay x y : path false x y -> reduces x y.
Proof.
  intros steps. induction steps; [now apply pinned|apply rt_refl|eapply rt_trans; eassumption].
Qed.

Print Assumptions replay.

From Wasm Require Import typing typing_inversion.
From Proof Require Import IndexDecoding HostExecution MeteredCalls.
From Proof Require StateAccess.
Local Notation words := ControlTargets.words.
Local Notation agrees := StateAccess.agrees.
Local Notation layout := MemoryExecution.layout.

Theorem access core all f s w ref tail m C op bs i vs ts :
  agrees s w -> Forall StoreEffects.valid (memories s) -> StateExecution.ready s w m ref C ->
  fetched all m f (op,bytes bs) -> StateExecution.item op bs i ->
  (StateExecution.enabled i || core && signed_load i)%bool = true ->
  be_typing C [i] (Tf (map typeof vs) ts) -> operands f = words vs ++ tail ->
  (exists state after us,
    agrees state after /\ layout after = layout w /\ output state = output s /\
    map typeof us = ts /\
    (forall prev, step_once all f prev s =
      More (continued f (words us ++ tail) (locals f)) prev state) /\
    forall caller n ls rest,
      path core (site w caller ref n ls vs i rest)
        (resumed after caller ref n ls us rest)) \/
  ((forall prev, step_once all f prev s = Done (Err (Trap,s))) /\
    forall caller n ls rest,
      path core (site w caller ref n ls vs i rest) (tt,w,caller,[AI_trap])).
Proof.
  intros same valid ready fetch ins permit typed stack.
  apply Bool.orb_true_iff in permit as [old|new].
  - assert (normal : standard i = true) by (unfold standard; now rewrite old,Bool.orb_true_r).
    destruct (StateExecution.execute _ _ _ _ _ _ _ _ _ _ _ _ _ same valid ready fetch ins old typed stack)
      as [(t & after & us & updated & stable & channel & types & move & step)|(trap & step)].
    + left. exists t,after,us. do 5 (split; [assumption|]).
      intros. apply rt_step. now apply Reference.instruction.
    + right. split; [assumption|]. intros. apply rt_step. now apply Reference.fault.
  - apply Bool.andb_true_iff in new as [revised signed].
    destruct ins as [ | | | |op bs align off t packed arg row| ]; try discriminate.
    destruct packed as [[tp []]|]; try discriminate.
    destruct (Load_typing typed) as (base & input & -> & present & _).
    destruct (StateExecution.pop_word _ _ input) as (below & k & -> & <-).
    destruct (StateExecution.memory_slot _ _ _ _ _ ready valid present)
      as (i & mem & max & bound & slot & _).
    rewrite ControlTargets.words_app, <- app_assoc in stack.
    pose proof (StateAccess.read all m f s w ref i mem op bs align off t _ k (words below ++ tail)
      same bound slot fetch arg row stack) as load.
    cbn zeta in load. destruct (Nat.leb _ _) eqn:ok.
    + destruct load as (x & move & step & value & raw & bits & _).
      left. exists s,w,(below ++ [MemoryLoads.of_word t x]).
      split; [assumption|]. split; [reflexivity|]. split; [reflexivity|]. split.
      * rewrite map_app. destruct t; reflexivity.
      * split.
        -- rewrite ControlTargets.words_app, <- app_assoc.
           cbn [words map rev app]. now rewrite bits.
        -- intros. apply rt_step. eapply extend; [exact revised|exact step|].
           destruct (MemoryLoads.load_shape _ _ _ row) as (width & size & sign & _).
           rewrite raw,width. rewrite width,size,sign in value. exact value.
    + destruct load as [trap step]. right. split; [assumption|].
      intros. apply rt_step. eapply invalid_address; eassumption.
Qed.

Print Assumptions access.
