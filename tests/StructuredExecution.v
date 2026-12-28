(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem typing typing_inversion interpreter_func.
From Wasm Require type_preservation.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ControlExecution
  HostExecution MeteredCalls EntryExecution FrameExecution.
From Proof Require CoreNumbers Reference StateExecution CallDispatch FunctionExecution FrameSteps LocalValues.
Import ListNotations interpreter_func.EmptyHost.
Local Open Scope bool_scope.
Module T := ControlTargets.
Local Notation words := T.words.
Local Notation word := GlobalValues.word.
Local Notation surround := MemoryExecution.surround.
Local Notation reduces := (reduce_trans (host_instance:=host_instance)).
Local Notation config := (unit * store_record * datatypes.frame * list administrative_instruction)%type.

(* The single-frame theorem excludes calls and works for any store.
   With calls enabled, progress also describes the transfer and the
   typed resumption. CallExecution resolves these in the linked store. *)
Inductive scope := single | linked_scope (with_state core : bool).
Definition calls mode := match mode with single => false | linked_scope _ _ => true end.
Definition stateful mode := match mode with single => false | linked_scope b _ => b end.

Definition revised mode := match mode with single => false | linked_scope _ b => b end.

Section Instructions.
Variable mode : scope.

Definition access_ok i := StateExecution.enabled i || revised mode && StateExecution.signed_load i.
Definition numeric_ok i := straight_line i || CoreNumbers.enabled i && revised mode.

Fixpoint supported i :=
  match i with
  | BI_block _ xs | BI_loop _ xs => forallb supported xs
  | BI_if _ xs ys => forallb supported xs && forallb supported ys
  | BI_call _ | BI_call_indirect _ => calls mode
  | BI_get_global _ | BI_set_global _ | BI_current_memory | BI_grow_memory
  | BI_load _ _ _ _ | BI_store _ _ _ _ => access_ok i && stateful mode
  | BI_br _ | BI_br_if _ | BI_br_table _ _ | BI_return => true
  | BI_binop _ _ | BI_unop _ _ | BI_cvtop _ _ _ _ => numeric_ok i
  | _ => straight_line i
  end.

Definition target l := match repeat_body l with None => outputs l | Some _ => [] end.
Definition expected_types rs ls := match ls with [] => rs | l::_ => outputs l end.

(* At a loop the label takes no arguments even when normal completion
   produces a result. The outermost label is the function itself. *)
Definition context_at C rs ls := upd_label C (map target ls ++ [rs]).

Definition segment C xs ps rs := be_typing C xs (Tf ps rs) /\ forallb supported xs = true.

Fixpoint scopes C rs ls : Prop :=
  match ls with
  | [] => True
  | l :: outer =>
      scopes C rs outer /\
      segment (context_at C rs outer) (suffix l)
        (map typeof (pending l) ++ outputs l) (expected_types rs outer) /\
      match repeat_body l with
      | None => True
      | Some body => segment (context_at C rs ls) body [] (outputs l)
      end
  end.

Lemma outer_scopes C rs inner ls : scopes C rs (inner ++ ls) -> scopes C rs ls.
Proof. induction inner; [auto|intros [outer _]; now apply IHinner]. Qed.

Lemma target_at C rs ls d ts : plop2 (context_at C rs ls) d ts = true ->
  (d = length ls /\ ts = rs) \/
  exists inner l outer, ls = inner ++ l :: outer /\ d = length inner /\ ts = target l.
Proof.
  unfold plop2. intros lookup. apply (ssrbool.elimT eqtype.eqP) in lookup.
  change (nth_error (map target ls ++ [rs]) d = Some ts) in lookup.
  revert ls lookup. induction d as [|d ih]; intros [|l ls] lookup.
  - left. now inversion lookup.
  - right. exists [],l,ls. now inversion lookup.
  - destruct d; discriminate.
  - destruct (ih ls lookup) as [[-> ->]|(inner & t & outer & -> & -> & ->)].
    + now left.
    + right. now exists (l::inner),t,outer.
Qed.

Lemma split_head C i rest ps rs : segment C (i :: rest) ps rs ->
  exists ts, be_typing C [i] (Tf ps ts) /\ supported i = true /\ segment C rest ts rs.
Proof.
  intros [typed allow].
  destruct (@be_composition_typing C [i] rest ps rs typed) as (ts & one & more).
  cbn [forallb] in allow. apply Bool.andb_true_iff in allow as [yes tail]. exists ts. unfold segment. auto.
Qed.

Lemma block_tag_ok rs : FunctionTyping.small rs = true -> block_tag (StackTyping.result_tag rs) = true.
Proof. destruct rs as [|[] rest]; reflexivity. Qed.

Definition pos f := (pc f,labels f,operands f).
Definition control_at (body : MeteredCalls.body) f item :=
  T.advance (snd body) (pc f) (labels f) (operands f) item (returns f).

Lemma fetch_control all m body f op bs tail :
  current all m f body -> skipn (pc f) (snd body) = (op,bs) :: tail ->
  structure op = true ->
  forall callers s, step_once all f callers s =
    More (positioned f (control_at body f (op,bs))) callers s.
Proof.
  intros [hit (bodies & wasm & found)] at_pc structured callers s.
  unfold step_once. rewrite hit,wasm,found,(cursor_index _ _ _ _ at_pc).
  assert (other : (eqb op 16 || eqb op 17) = false).
  { destruct (Nat.eq_dec op 16) as [->|a]; [discriminate|].
    destruct (Nat.eq_dec op 17) as [->|b]; [discriminate|].
    unfold eqb. now rewrite (proj2 (Nat.eqb_neq _ _) a), (proj2 (Nat.eqb_neq _ _) b). }
  unfold MeteredCalls.instruction. now rewrite other,structured.
Qed.

Definition complete result callers s :=
  match result with
  | Some vs => MeteredCalls.leave (words vs) callers s
  | None => Done (Err (Trap,s))
  end.

Definition call_type C (selector : option Wasm_int.Int32.int) j :=
  nth_error (match selector with None => tc_func_t C | Some _ => tc_types_t C end) j.

Definition pick all m index (selector : option Wasm_int.Int32.int) j s :=
  match selector with
  | None => Some (ImportResolution.FunctionAddresses.address index (functions (refs m)) j)
  | Some c => resolve all m (entries s) j (word (VAL_int32 c) mod 2 ^ 32)
  end.

(* The number of flat instructions still ahead bounds consecutive
   steps that can be simulated without performing a reduction. *)
Definition remaining (all : list instance) f :=
  match nth_error all (fst (address f)) with
  | Some m => size_of m (address f) - pc f
  | None => 0
  end.

Lemma forward all m f g body :
  current all m f body -> pc f < length (snd body) ->
  address g = address f -> pc f < pc g -> remaining all g < remaining all f.
Proof.
  intros [hit (bodies & impl & found)] valid same later.
  assert (size_of m (address f) = length (snd body)) as size.
  { apply sized. unfold code_size. rewrite impl,lookup,found. reflexivity. }
  unfold remaining. rewrite same,hit,size. lia.
Qed.

Lemma walked all m f item xs env :
  fetched all m f item -> remaining all (continued f xs env) < remaining all f.
Proof.
  intros [hit (bodies & body & impl & found & at_pc)].
  eapply forward with (m:=m) (body:=body).
  - split; [assumption|now exists bodies].
  - apply nth_error_Some. now rewrite at_pc.
  - reflexivity.
  - change (pc f < pc f + 1). lia.
Qed.

Section Function.
Variable bound : nat -> datatypes.instance -> Prop.
Variable all : list instance.
Variable m : instance.
Variable body : MeteredCalls.body.
Variable C : t_context.
Variable rs : result_type.
Variable w : store_record.
Variable caller : datatypes.frame.

Local Notation code := (snd body).
Local Notation start_at ref ls stack rest :=
  (body_at w caller ref (length rs) ls (surround stack [] rest)).
Local Notation finish result := (tt,w,caller,FunctionExecution.result_code result).

Definition matches f ref :=
  current all m f body /\ length rs = (if returns f then 1 else 0) /\
  FrameExecution.agrees C (locals f) ref /\ bound (fst (address f)) (f_inst ref).

(* A jump may leave one end marker or a function return for the
   metered machine to consume after WasmCert has already unwound. *)
Inductive synced : activation -> config -> Prop :=
| running f ref ls vs rest :
    matches f ref -> scopes C rs ls ->
    segment (context_at C rs ls) rest (map typeof vs) (expected_types rs ls) ->
    T.aligned code (pos f) ls vs rest ->
    synced f (start_at ref ls vs rest)
| pending_end f cfg tail :
    current all m f body -> skipn (pc f) code = (11,[]) :: tail ->
    labels f <> [] ->
    synced (positioned f (control_at body f (11,[]))) cfg ->
    synced f cfg
| pending_return f vs :
    current all m f body -> skipn (pc f) code = [] -> operands f = words vs ->
    map typeof vs = rs -> length vs <= 1 -> synced f (finish (Some vs)).

(* The library checks for extra operands before finishing. The
   top-first machine can omit that check on synchronized frames. *)
Lemma return_stack f cfg :
  synced f cfg -> current all m f body /\
    (length code <= pc f -> length (operands f) <= 1).
Proof.
  intros state. destruct state as
    [f ref ls vs instrs [loaded [arity _]] nested [typed _] aligned|
     f cfg tail loaded here nonempty ready|f vs loaded last stack types small].
  all: split; [assumption|intro past].
  - destruct aligned as [stack (tree & tail & corr & here & ctx)].
    rewrite skipn_all2 in here by assumption.
    destruct corr; try discriminate. cbn in here. subst tail.
    inversion ctx; subst.
    + apply empty_typing in typed. change (map typeof vs = rs) in typed.
      rewrite stack. cbn [T.saved]. unfold words.
      rewrite app_nil_r,rev_length,map_length,<- (map_length typeof vs),typed,arity.
      destruct (returns f); lia.
    + match goal with d : T.destination _ _ _ _ [] |- _ => inversion d; subst end.
      match goal with marker : T.marker [] _ |- _ => inversion marker end.
  - rewrite skipn_all2 in here by assumption. discriminate.
  - rewrite stack. unfold words. now rewrite rev_length,map_length.
Qed.

Lemma cursor f dest :
  current all m f body -> pc f < length code -> pc f < fst (fst dest) ->
  remaining all (positioned f dest) < remaining all f.
Proof.
  intros loaded valid later. eapply forward; [exact loaded|exact valid|reflexivity|exact later].
Qed.

Lemma present f item tail :
  skipn (pc f) code = item :: tail -> pc f < length code.
Proof.
  intros here. apply nth_error_Some. now rewrite (cursor_index _ _ _ _ here).
Qed.

(* For a backward jump the branch itself is an actual WasmCert
   reduction, even when re-entering the loop restores the same code. *)
Definition advances f g before after :=
  remaining all g < remaining all f \/
  exists x y, Reference.path (revised mode) before x /\
    reduce_tuple (host_instance:=host_instance) x y /\ Reference.path (revised mode) y after.

Inductive progress (f : activation) (before : config) : Prop :=
| continuing g after :
    (forall callers s, step_once all f callers s = More g callers s) ->
    Reference.path (revised mode) before after -> advances f g before after ->
    synced g after -> progress f before
| completed result :
    (forall callers s, step_once all f callers s = complete result callers s) ->
    Reference.path (revised mode) before (finish result) ->
    (match result with Some vs => map typeof vs = rs | None => True end) ->
    progress f before
| calling ref ls below rest selector j args results tail :
    calls mode = true ->
    bound (fst (address f)) (f_inst ref) ->
    call_type C selector j = Some (Tf (map typeof args) results) ->
    before = body_at w caller ref (length rs) ls
      (surround below (FunctionExecution.call_code args selector j) rest) ->
    (forall callers s, step_once all f callers s =
      match pick all m (fst (address f)) selector j s with
      | None => Done (Err (Trap,s))
      | Some addr => enter all addr (continued f (words args ++ tail) (locals f)) callers s
      end) ->
    (forall vs, map typeof vs = results ->
      synced (continued f (words vs ++ tail) (locals f)) (start_at ref ls (below ++ vs) rest)) ->
    progress f before
| accessing ref ls vs rest op bs i ts :
    stateful mode = true ->
    bound (fst (address f)) (f_inst ref) ->
    before = start_at ref ls vs (i::rest) ->
    fetched all m f (op,bytes bs) -> StateExecution.item op bs i -> access_ok i = true ->
    be_typing (context_at C rs ls) [i] (Tf (map typeof vs) ts) ->
    operands f = words vs ++ T.saved ls ->
    (forall us, map typeof us = ts ->
      synced (continued f (words us ++ T.saved ls) (locals f)) (start_at ref ls us rest)) ->
    progress f before.

Lemma moved f ref p : matches f ref -> matches (positioned f p) ref.
Proof. intros ok. exact ok. Qed.

Lemma aligned_at f p ls vs rest : T.aligned code p ls vs rest ->
  T.aligned code (pos (positioned f p)) ls vs rest.
Proof. destruct p as [[pc labels] stack]. auto. Qed.

Lemma single_fault item stack env cost :
  interrupted [item] stack env cost -> fault item stack env.
Proof.
  intros ([|x before] & bad & later & ys & mid & split & count & steps & stop).
  - injection split as -> _. inversion steps; subst. exact stop.
  - injection split as _ impossible. apply (f_equal (@length token)) in impossible.
    rewrite app_length in impossible. cbn [length] in impossible. lia.
Qed.

Lemma plain f ref ls vs i rest op bs tree tail :
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) (i::rest) (map typeof vs) (expected_types rs ls) ->
  straight_line i = true -> FunctionBridge.instruction op bs i -> corresponds tree rest ->
  operands f = words vs ++ T.saved ls ->
  skipn (pc f) code = (op,bytes bs) :: emit tree tail ->
  T.context code tail (labels f) ls ->
  progress f (start_at ref ls vs (i::rest)).
Proof.
  intros [loaded [size [same linked]]] nested typed allowed ins corr stack here context.
  destruct (split_head _ _ _ _ _ typed) as (ts & one & _ & more).
  assert (pair : Forall2 encoded [(op,bytes bs)] [i]).
  { constructor; [now exists op,bs|constructor]. }
  assert (enabled : forallb straight_line [i] = true) by (cbn [forallb]; now rewrite allowed).
  pose proof (at_cursor _ _ _ _ _ _ loaded here) as hit.
  destruct (typed_moves _ _ _ one enabled _ pair (locals f) ref vs same eq_refl [] (T.saved ls)) as
    [(final & after & values & ok & kept & types & steps & reduced)|(_ & [cost stop] & trapped)].
  - cbn [app] in steps. inversion steps as [|? ? ? ? ? ys env' ? ? pure move last]; subst.
    inversion last; subst.
    eapply continuing with (g:=continued f (words values ++ T.saved ls) final)
      (after:=start_at after ls values rest).
    + intros. now rewrite (operand_step _ _ _ _ _ _ _ hit pure), stack, move.
    + apply rt_step. apply Reference.instruction.
      * unfold Reference.standard. now rewrite allowed.
      * exact (reduced w).
    + left. eapply walked. exact hit.
    + apply running; [|assumption|assumption|].
      { split; [exact loaded|]. split; [exact size|]. split; [exact ok|now rewrite kept]. }
      split; [reflexivity|]. exists tree,tail. split; [exact corr|]. split.
      * exact (T.advance_pc _ _ _ _ here).
      * exact context.
  - apply (completed _ _ None).
    + intros. exact (single_fault _ _ _ _ stop all m f callers s hit stack eq_refl).
    + apply rt_step. apply (Reference.fault _ _ _ _ _ _ _ i rest).
      * unfold Reference.standard. now rewrite allowed.
      * exact (trapped w).
    + exact I.
Qed.

Lemma leave_scope f ref l ls vs :
  matches f ref -> scopes C rs (l::ls) -> map typeof vs = outputs l ->
  T.aligned code (pos f) (l::ls) vs [] ->
  progress f (start_at ref (l::ls) vs []).
Proof.
  intros frame [outer [more repeat]] types inside.
  assert (reduce : Reference.path (revised mode) (start_at ref (l::ls) vs [])
    (start_at ref ls (pending l ++ vs) (suffix l))).
  { unfold MemoryExecution.surround. rewrite app_nil_r,map_app, <- app_assoc.
    apply rt_step,Reference.control. now apply ControlExecution.leave. }
  assert (ready : forall p,
    T.aligned code p ls (pending l ++ vs) (suffix l) ->
    synced (positioned f p) (start_at ref ls (pending l ++ vs) (suffix l))).
  { intros p aligned. apply running; [now apply moved|assumption| |now apply aligned_at].
    now rewrite map_app,types. }
  destruct (T.finish_label _ _ _ _ _ _ _ (returns f) inside)
    as (op & tail & here & [[-> finish]|[-> finish]]).
  - eapply continuing; [exact (fetch_control _ _ _ _ _ _ _ (proj1 frame) here eq_refl)|exact reduce| |].
    { left. apply cursor; [exact (proj1 frame)|exact (present _ _ _ here)|].
      change (pc f < pc f + 1). lia. }
    now apply ready.
  - eapply continuing; [exact (fetch_control _ _ _ _ _ _ _ (proj1 frame) here eq_refl)|exact reduce| |].
    { left. apply cursor; [exact (proj1 frame)|exact (present _ _ _ here)|].
      change (pc f < T.landing code (pc f+1) 0 false). unfold T.landing. lia. }
    destruct finish as [nonempty [hit aligned]].
    eapply pending_end; [exact (proj1 frame)|exact hit|exact nonempty|apply (ready _ aligned)].
Qed.

Lemma finish_segment f ref ls vs :
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) [] (map typeof vs) (expected_types rs ls) ->
  T.aligned code (pos f) ls vs [] ->
  progress f (start_at ref ls vs []).
Proof.
  intros frame nested [typed _] aligned. apply empty_typing in typed.
  destruct ls as [|l ls]; [|now apply leave_scope].
  destruct aligned as [stack (tree & tail & corr & here & ctx)].
  inversion corr; subst. inversion ctx; subst.
  apply (completed _ _ (Some vs)).
  - intros. rewrite (end_step _ _ _ _ _ _ (proj1 frame) here), stack.
    cbn [T.saved]. now rewrite app_nil_r.
  - unfold MemoryExecution.surround. rewrite app_nil_r.
    change (map typeof vs = rs) in typed. rewrite <- typed,map_length.
    apply rt_step,Reference.finish.
  - exact typed.
Qed.

Lemma block_progress f ref ls vs tag tree xs rest ys tail :
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) (B.Scope 2 tag xs ys) (map typeof vs) (expected_types rs ls) ->
  operands f = words vs ++ T.saved ls ->
  block_tag tag = true -> corresponds tree xs -> corresponds rest ys ->
  T.context code tail (labels f) ls ->
  skipn (pc f) code = emit (Scope 2 tag tree rest) tail ->
  progress f (start_at ref ls vs (B.Scope 2 tag xs ys)).
Proof.
  intros frame nested typed stack valid linked next context here.
  destruct (split_head _ _ _ _ _ typed) as (ts & one & allowed & more).
  destruct (Block_typing one) as (base & input & -> & inner).
  rewrite seq.cats0 in input. subst base.
  eapply continuing with (after:=start_at ref (T.scope_label vs tag ys :: ls) [] xs).
  - exact (fetch_control all m body f 2 [tag] _ (proj1 frame) here eq_refl).
  - apply rt_step,Reference.control. apply ControlExecution.enter_block.
  - left. apply cursor; [exact (proj1 frame)|exact (present _ _ _ here)|].
    change (pc f < pc f + 1). lia.
  - apply running; [now apply moved| |now split|].
    + split; [assumption|]. now split.
    + apply aligned_at. unfold control_at. rewrite stack.
      exact (T.enter_block _ _ _ _ _ _ _ _ _ _ _ _ valid linked next context here).
Qed.

Lemma loop_progress f ref ls vs tag tree xs rest ys tail :
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) (B.Scope 3 tag xs ys) (map typeof vs) (expected_types rs ls) ->
  operands f = words vs ++ T.saved ls ->
  corresponds tree xs -> corresponds rest ys ->
  T.context code tail (labels f) ls ->
  skipn (pc f) code = emit (Scope 3 tag tree rest) tail ->
  progress f (start_at ref ls vs (B.Scope 3 tag xs ys)).
Proof.
  intros frame nested typed stack linked next context here.
  destruct (split_head _ _ _ _ _ typed) as (ts & one & allowed & more).
  destruct (Loop_typing one) as (base & input & -> & inner).
  rewrite seq.cats0 in input. subst base.
  set (l := Label vs (B.block_result tag) (Some xs) ys).
  eapply continuing with (after:=start_at ref (l::ls) [] xs).
  - exact (fetch_control all m body f 3 [tag] _ (proj1 frame) here eq_refl).
  - apply rt_step,Reference.control. apply ControlExecution.enter_loop.
  - left. apply cursor; [exact (proj1 frame)|exact (present _ _ _ here)|].
    change (pc f < pc f + 1). lia.
  - apply running; [now apply moved| |now split|].
    + split; [assumption|]. split; [assumption|now split].
    + apply aligned_at. unfold control_at. rewrite stack.
      exact (T.enter_loop _ _ _ _ _ _ _ _ _ _ _ _ linked next context here).
Qed.

Lemma pop_condition vs ts : map typeof vs = ts ++ [T_i32] ->
  exists stack c, vs = stack ++ [VAL_int32 c] /\ map typeof stack = ts.
Proof.
  intros typed. destruct (split_types _ _ _ typed) as (stack & [|[] [|v extra]] & -> & same & cond);
    try discriminate. eauto.
Qed.

(* Both encodings of if use the same typing and reduction rules.
   Only the search for the first instruction of the false arm differs. *)
Lemma if_progress f ref ls vs tag yes no rest tail :
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) (B.Choice tag yes no rest) (map typeof vs) (expected_types rs ls) ->
  operands f = words vs ++ T.saved ls ->
  skipn (pc f) code = (4,[tag]) :: tail ->
  (forall stack c,
    T.aligned code (T.advance code (pc f) (labels f)
      (word (VAL_int32 c) :: words stack ++ T.saved ls) (4,[tag]) (returns f))
      (T.scope_label stack tag rest :: ls) [] (if condition c then yes else no)) ->
  progress f (start_at ref ls vs (B.Choice tag yes no rest)).
Proof.
  intros frame nested typed stack here linked.
  destruct (split_head _ _ _ _ _ typed) as (ts & one & allowed & more).
  destruct (If_typing one) as (base & input & -> & a & b).
  destruct (pop_condition _ _ input) as (below & c & -> & <-).
  cbn [supported] in allowed. apply Bool.andb_true_iff in allowed as [left right].
  eapply continuing with (after:=start_at ref (T.scope_label below tag rest :: ls)
    [] (if condition c then yes else no)).
  - exact (fetch_control all m body f 4 [tag] _ (proj1 frame) here eq_refl).
  - unfold MemoryExecution.surround. rewrite map_app, <- app_assoc.
    eapply rt_trans.
    + apply rt_step,Reference.control. apply (decide _ _ below rest c (B.block_result tag) yes no).
    + apply rt_step,Reference.control. apply ControlExecution.enter_block.
  - left. apply cursor; [exact (proj1 frame)|exact (present _ _ _ here)|].
    change (pc f < if eqb (StoreViews.get_or (operands f) 0 0) 0
      then T.landing code (pc f+1) 0 true else pc f+1).
    unfold T.landing. destruct (eqb _ _); lia.
  - apply running; [now apply moved| | |].
    + split; [assumption|]. now split.
    + destruct (condition c); now split.
    + apply aligned_at. unfold control_at. rewrite stack,T.words_app, <- app_assoc.
      apply linked.
Qed.

Definition destination f ls stack d :=
  T.jump code (pc f+1) (labels f) (words stack ++ T.saved ls) d (returns f).

Lemma branch_progress f ref ls before stack rest d ts base :
  matches f ref -> scopes C rs ls ->
  plop2 (context_at C rs ls) d ts = true -> map typeof stack = base ++ ts ->
  pc f < length code ->
  T.aligned code (pc f+1,labels f,words stack ++ T.saved ls) ls stack rest ->
  (forall callers s, step_once all f callers s =
    More (positioned f (destination f ls stack d)) callers s) ->
  Reference.path (revised mode) before (start_at ref ls stack (BI_br d :: rest)) ->
  progress f before.
Proof.
  intros frame nested target_type typed valid aligned step branch.
  destruct (split_types _ _ _ typed) as (below & vs & -> & _ & result).
  replace (surround (below ++ vs) [] (BI_br d :: rest))
    with (branch_code below vs d rest) in branch by
    (unfold branch_code,MemoryExecution.surround; now rewrite map_app, <- !app_assoc).
  destruct (target_at _ _ _ _ _ target_type) as [[-> ->]|(inner & l & outer & -> & -> & ->)].
  - destruct aligned as [_ (tree & tail & corr & here & ctx)].
    assert (count : length vs = (if returns f then 1 else 0))
      by (rewrite <- (map_length typeof vs),result; exact (proj1 (proj2 frame))).
    unfold destination in step. rewrite T.words_app, <- app_assoc, <- (T.same_depth _ _ _ _ ctx),
      (T.jump_exit _ _ _ _ _ _ count) in step.
    eapply continuing with (after:=finish (Some vs)); [exact step| | |].
    + eapply rt_trans; [exact branch|]. rewrite <- result,map_length. apply rt_step,Reference.exit.
    + left. apply cursor; [exact (proj1 frame)|exact valid|exact valid].
    + apply pending_return; [exact (proj1 frame)|apply skipn_all|reflexivity|assumption|].
      rewrite count. destruct (returns f); lia.
  - assert (count : length vs = arity l).
    { rewrite <- (map_length typeof vs),result. unfold target,arity. now destruct (repeat_body l). }
    pose proof (T.unwind _ _ _ _ _ _ _ _ _ (returns f) _ aligned count) as resumed.
    pose proof (outer_scopes _ _ inner _ nested) as kept.
    pose proof (rt_step _ _ _ _
      (Reference.jump (revised mode) w caller ref (length rs) inner l outer below vs rest count)) as unwind.
    pose proof (branch_reduction w caller ref (length rs) inner l outer below vs rest count) as jump.
    fold (destination f (inner ++ l :: outer) (below ++ vs) (length inner)) in resumed.
    destruct l as [pending results [loop|] suffix].
    + unfold T.resumed in resumed. cbn [repeat_body] in resumed.
      cbn [arity repeat_body] in count. apply length_zero_iff_nil in count. subst vs.
      eapply continuing with (after:=start_at ref (Label pending results (Some loop) suffix::outer) [] loop);
        [exact step| | |].
      * eapply rt_trans; [exact branch|]. eapply rt_trans; [exact unwind|].
        apply rt_step,Reference.control. apply ControlExecution.enter_loop.
      * right. eexists _,_. split; [exact branch|]. split; [exact jump|].
        apply rt_step,Reference.control. apply ControlExecution.enter_loop.
      * apply running; [now apply moved|assumption|exact (proj2 (proj2 kept))|now apply aligned_at].
    + cbn [continuation repeat_body ControlExecution.suffix ControlExecution.pending] in jump,unwind.
      unfold MemoryExecution.surround in jump,unwind. rewrite <- !app_assoc in jump,unwind.
      eapply continuing with (after:=start_at ref outer (pending ++ vs) suffix); [exact step| | |].
      * unfold MemoryExecution.surround. rewrite map_app, <- !app_assoc.
        eapply rt_trans; [exact branch|exact unwind].
      * right. eexists _,_. split; [exact branch|]. split; [exact jump|].
        unfold MemoryExecution.surround. rewrite map_app, <- !app_assoc. apply rt_refl.
      * unfold T.resumed in resumed. cbn [repeat_body] in resumed.
        destruct (destination _ _ _ _) as [[k labels'] xs].
        destruct resumed as [nonempty [hit linked]].
        eapply pending_end; [exact (proj1 frame)|exact hit|exact nonempty|].
        apply running; [exact frame|exact (proj1 kept)| |exact linked].
        rewrite map_app,result. exact (proj1 (proj2 kept)).
Qed.

Lemma return_progress f ref ls vs rest :
  tc_return C = Some rs ->
  matches f ref ->
  segment (context_at C rs ls) (BI_return::rest) (map typeof vs) (expected_types rs ls) ->
  (exists tail, skipn (pc f) code = (15,[]) :: tail) ->
  T.aligned code (pc f+1,labels f,operands f) ls vs rest ->
  progress f (start_at ref ls vs (BI_return::rest)).
Proof.
  intros declared frame typed [tail here] aligned.
  destruct (split_head _ _ _ _ _ typed) as (ts & one & _).
  destruct (Return_typing one) as (ret & base & input & returns_eq).
  change (tc_return C = Some ret) in returns_eq. rewrite declared in returns_eq.
  injection returns_eq as <-.
  destruct (split_types _ _ _ input) as (below & results & -> & _ & same).
  assert (count : length results = (if returns f then 1 else 0))
    by (rewrite <- (map_length typeof results),same; exact (proj1 (proj2 frame))).
  destruct (T.return_execution w caller ref _ _ _ _ _ _ _ _ (returns f) aligned count)
    as [dest _].
  eapply continuing with (after:=finish (Some results)).
  - exact (fetch_control _ _ _ _ _ _ _ (proj1 frame) here eq_refl).
  - unfold MemoryExecution.surround. rewrite map_app, <- app_assoc, <- same,map_length.
    apply rt_step. pose proof (Reference.early (revised mode) w caller ref ls below results rest) as ret.
    unfold MemoryExecution.surround in ret. now rewrite <- app_assoc in ret.
  - left. unfold control_at. rewrite dest.
    apply cursor; [exact (proj1 frame)|exact (present _ _ _ here)|exact (present _ _ _ here)].
  - unfold control_at. rewrite dest. apply pending_return;
      [exact (proj1 frame)|apply skipn_all|reflexivity|assumption|].
    rewrite count. destruct (returns f); lia.
Qed.

Lemma br_progress f ref ls vs rest bs d tail :
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) (BI_br d::rest) (map typeof vs) (expected_types rs ls) ->
  field_at bs d [] ->
  skipn (pc f) code = (12,bytes bs) :: tail ->
  T.aligned code (pc f+1,labels f,operands f) ls vs rest ->
  progress f (start_at ref ls vs (BI_br d::rest)).
Proof.
  intros frame nested typed field here aligned.
  destruct (split_head _ _ _ _ _ typed) as (ts & one & _).
  destruct (Break_typing one) as (result & base & _ & lookup & input).
  pose proof (proj1 aligned) as stack. rewrite stack in aligned.
  eapply branch_progress; [exact frame|exact nested|exact lookup|exact input|
    exact (present _ _ _ here)|exact aligned| |apply rt_refl].
  intros. rewrite (fetch_control _ _ _ _ _ _ _ (proj1 frame) here eq_refl).
  unfold control_at. rewrite stack,(T.branch _ _ _ _ _ _ _ field). reflexivity.
Qed.

Lemma selected_target ctx choices d ts k :
  seq.all (fun i => ssrnat.leq (S i) (length (tc_label ctx)) && plop2 ctx i ts)
    (choices ++ [d]) = true ->
  plop2 ctx (nth k choices d) ts = true.
Proof.
  revert k. induction choices as [|i choices ih]; intros [|k] all_ok;
    cbn [app seq.all nth] in all_ok |- *;
    apply Bool.andb_true_iff in all_ok as [one rest]; apply Bool.andb_true_iff in one as [_ ok]; auto.
Qed.

Lemma br_if_progress f ref ls vs rest bs d tail :
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) (BI_br_if d::rest) (map typeof vs) (expected_types rs ls) ->
  field_at bs d [] ->
  skipn (pc f) code = (13,bytes bs) :: tail ->
  T.aligned code (pc f+1,labels f,operands f) ls vs rest ->
  progress f (start_at ref ls vs (BI_br_if d::rest)).
Proof.
  intros frame nested typed field here [stack aligned].
  destruct (split_head _ _ _ _ _ typed) as (ts & one & _ & more).
  destruct (Br_if_typing one) as (base & result & types & input & _ & lookup).
  destruct (pop_condition _ _ input) as (below & c & -> & same).
  rewrite T.words_app, <- app_assoc in stack.
  assert (step : forall callers s, step_once all f callers s =
    More (positioned f (if condition c then destination f ls below d
      else (pc f+1,labels f,words below ++ T.saved ls))) callers s).
  { intros. exact (MeteredCalls.branch_if all m f body callers s bs d c _ _
      (proj1 frame) here field stack). }
  pose proof (rt_step _ _ _ _ (Reference.control (revised mode) w caller (length rs) _ _ _ _ _ _
    (conditional_branch ref ls below rest d c))) as choose.
  unfold MemoryExecution.surround in choose |- *. rewrite map_app, <- app_assoc.
  destruct (condition c).
  - eapply branch_progress with (stack:=below) (base:=base) (rest:=rest);
      [exact frame|exact nested|exact lookup|rewrite same; exact types|
       exact (present _ _ _ here)|now split|exact step|exact choose].
  - eapply continuing; [exact step|exact choose| |].
    { left. apply cursor; [exact (proj1 frame)|exact (present _ _ _ here)|].
      change (pc f < pc f + 1). lia. }
    apply (running _ ref ls below rest); [now apply moved|assumption|now rewrite same|now split].
Qed.

Lemma br_table_progress f ref ls vs rest bs choices d tail :
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) (BI_br_table choices d::rest) (map typeof vs) (expected_types rs ls) ->
  table_bytes bs choices d ->
  skipn (pc f) code = (14,bytes bs) :: tail ->
  T.aligned code (pc f+1,labels f,operands f) ls vs rest ->
  progress f (start_at ref ls vs (BI_br_table choices d::rest)).
Proof.
  intros frame nested typed field here [stack aligned].
  destruct (split_head _ _ _ _ _ typed) as (ts & one & _).
  destruct (Br_table_typing one) as (base & result & input & targets).
  rewrite seq.catA in input. destruct (pop_condition _ _ input) as (below & c & -> & same).
  rewrite T.words_app, <- app_assoc in stack.
  pose proof (selected_target _ _ _ _ (Wasm_int.nat_of_uint i32m c) targets) as lookup.
  eapply branch_progress with (stack:=below) (base:=base) (rest:=rest);
    [exact frame|exact nested|exact lookup|exact same|exact (present _ _ _ here)|now split| |].
  - intros. rewrite (fetch_control _ _ _ _ _ _ _ (proj1 frame) here eq_refl).
    unfold control_at. rewrite stack. cbn [words map rev app].
    rewrite (T.dispatch _ _ _ _ _ _ _ _ _ field). reflexivity.
  - unfold MemoryExecution.surround. rewrite map_app, <- app_assoc.
    apply rt_step,Reference.control. apply (table_branch _ _ below rest choices d c).
Qed.

Lemma leaf_cases op bs i :
  FunctionBridge.instruction op bs i -> supported i = true ->
  (stateful mode = true /\ StateExecution.item op bs i /\ access_ok i = true) \/
  (revised mode = true /\ CoreNumbers.enabled i = true) \/
  straight_line i = true \/
  (op = 15 /\ bs = [] /\ i = BI_return) \/
  (exists d, op = 12 /\ i = BI_br d /\ field_at bs d []) \/
  (exists d, op = 13 /\ i = BI_br_if d /\ field_at bs d []) \/
  (exists ids d, op = 14 /\ i = BI_br_table ids d /\ table_bytes bs ids d) \/
  (exists j, op = 16 /\ i = BI_call j /\ field_at bs j []) \/
  (exists j, op = 17 /\ i = BI_call_indirect j /\ field_at bs j [Byte.x00]).
Proof.
  intros ins allowed. destruct (StateExecution.access_instruction i) eqn:enabled.
  - left. assert (access_ok i && stateful mode = true) as both.
    { destruct i; try discriminate; exact allowed. }
    apply Bool.andb_true_iff in both. split; [tauto|].
    split; [exact (StateExecution.classified _ _ _ ins enabled)|tauto].
  - right. destruct (CoreNumbers.enabled i) eqn:extra.
    + left. split; [|reflexivity].
      assert (numeric_ok i = true) as ok by (destruct i; try discriminate; exact allowed).
      assert (old : straight_line i = false).
      { pose proof (Reference.disjoint i ltac:(now rewrite extra)) as other.
        apply Bool.orb_false_iff in other. tauto. }
      unfold numeric_ok in ok. now rewrite extra,old in ok.
    + right. destruct ins; try (left; exact allowed); try discriminate.
      * now right; left.
      * right. right. left. eauto.
      * right. right. right. left. eauto.
      * do 4 right. left. eauto.
      * do 5 right. left. eauto.
      * do 6 right. eauto.
      * left. match goal with r : row _ _ _ _ |- _ =>
          cbn [row seq combine In] in r;
          destruct r as [e|[e|[e|[e|[e|[]]]]]]; inversion e; subst; try discriminate; exact allowed
        end.
      * left. match goal with r : access_at _ _ |- _ =>
          pose proof (in_combine_r _ _ _ _ r) as possible;
          cbn [StackTyping.accesses In] in possible;
          repeat destruct possible as [<-|possible]; first [discriminate|contradiction]
        end.
      * left. match goal with r : FunctionBridge.numeric _ _ |- _ =>
          pose proof (in_combine_r _ _ _ _ r) as possible
        end.
        assert (test : forallb (fun row => match row with
          | Some j => NumericExecution.numeric_kind j | None => false end)
          StackTyping.instructions = true) by reflexivity.
        apply forallb_forall with (x:=Some i) in test; [|exact possible].
        destruct i; try discriminate; try exact allowed; cbn [supported] in allowed;
          unfold numeric_ok in allowed; now rewrite extra,Bool.andb_false_l,Bool.orb_false_r in allowed.
Qed.

Lemma resumed_call f ref ls below rest results vs :
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) rest (map typeof below ++ results) (expected_types rs ls) ->
  (exists tree tail, corresponds tree rest /\ skipn (pc f+1) code = emit tree tail /\
    T.context code tail (labels f) ls) ->
  map typeof vs = results ->
  synced (continued f (words vs ++ words below ++ T.saved ls) (locals f))
    (start_at ref ls (below ++ vs) rest).
Proof.
  intros frame nested typed aligned same. apply running; [exact frame|exact nested| |].
  - now rewrite map_app,same.
  - split; [now rewrite T.words_app, <- app_assoc|exact aligned].
Qed.

Lemma leaf_progress f ref ls vs op bs i tree rest tail :
  tc_return C = Some rs ->
  matches f ref -> scopes C rs ls ->
  segment (context_at C rs ls) (i::rest) (map typeof vs) (expected_types rs ls) ->
  FunctionBridge.instruction op bs i -> corresponds tree rest ->
  operands f = words vs ++ T.saved ls ->
  skipn (pc f) code = (op,bytes bs) :: emit tree tail ->
  T.context code tail (labels f) ls ->
  progress f (start_at ref ls vs (i::rest)).
Proof.
  intros declared frame nested typed ins linked stack here ctx.
  destruct (split_head _ _ _ _ _ typed) as (ts & one & allowed & more).
  assert (after : T.aligned code (pc f+1,labels f,operands f) ls vs rest).
  { split; [assumption|]. exists tree,tail. split; [assumption|].
    split; [exact (T.advance_pc _ _ _ _ here)|assumption]. }
  destruct (leaf_cases _ _ _ ins allowed) as
    [(enabled & access & permit)|[(core & extra)|[ok|[(-> & -> & ->)|[(d & -> & -> & index)|[(d & -> & -> & index)|[(ids & d & -> & -> & index)|
     [(j & -> & -> & index)|(j & -> & -> & index)]]]]]]]].
  - eapply (accessing _ _ ref ls vs rest op bs i ts);
      [assumption|exact (proj2 (proj2 (proj2 frame)))|reflexivity|
       exact (at_cursor _ _ _ _ _ _ (proj1 frame) here)|assumption|assumption|assumption|assumption|].
    intros us types. apply running; [exact frame|exact nested|now rewrite types|].
    split; [reflexivity|exact (proj2 after)].
  - destruct (CoreNumbers.execute _ _ _ _ _ _ ins extra one) as
      (row & below & args & t & -> & -> & [out calc] & exact_step).
    destruct (proj1 (exact_step out (words below ++ T.saved ls) (locals f)) calc) as [types move].
    pose proof (at_cursor _ _ _ _ _ _ (proj1 frame) here) as hit.
    rewrite T.words_app, <- app_assoc in stack.
    destruct out as [v|].
    + eapply continuing with (g:=continued f (words [v] ++ words below ++ T.saved ls) (locals f))
        (after:=start_at ref ls (below ++ [v]) rest).
      * intros. rewrite (operand_step _ _ _ _ _ _ _ hit (numeric_pure _ _ row)), stack,move. reflexivity.
      * apply rt_step. exact (Reference.numeric _ _ _ _ _ _ _ _ _ _ _ core calc).
      * left. eapply walked. exact hit.
      * eapply resumed_call; [exact frame|exact nested|exact more|exact (proj2 after)|].
        cbn [map]. now rewrite types.
    + apply (completed _ _ None).
      * intros. now rewrite (operand_step _ _ _ _ _ _ _ hit (numeric_pure _ _ row)),stack,move.
      * apply rt_step. exact (Reference.numeric _ _ _ _ _ _ _ _ _ _ _ core calc).
      * exact I.
  - exact (plain _ _ _ _ _ _ _ _ _ _ frame nested typed ok ins linked stack here ctx).
  - eapply return_progress; [assumption|assumption|assumption|eexists; exact here|assumption].
  - exact (br_progress _ _ _ _ _ _ _ _ frame nested typed index here after).
  - exact (br_if_progress _ _ _ _ _ _ _ _ frame nested typed index here after).
  - exact (br_table_progress _ _ _ _ _ _ _ _ _ frame nested typed index here after).
  - destruct (Call_typing one) as (base & ps & results & _ & signature & input & ->).
    destruct (split_types _ _ _ input) as (below & args & -> & <- & <-).
    apply (calling _ _ ref ls below rest None j args results (words below ++ T.saved ls));
      [exact allowed|exact (proj2 (proj2 (proj2 frame)))|exact signature| | |].
    + unfold FunctionExecution.call_code,MemoryExecution.surround. rewrite map_app, <- !app_assoc. reflexivity.
    + intros. rewrite (direct _ _ _ _ _ _ (at_cursor _ _ _ _ _ _ (proj1 frame) here)),
        (proj1 (T.decoded _ _ _ index)).
      unfold pick. unfold MeteredCalls.next. rewrite stack,T.words_app, <- app_assoc. reflexivity.
    + intros. eapply resumed_call; [exact frame|exact nested|exact more|exact (proj2 after)|assumption].
  - destruct (Call_indirect_typing one) as (ps & results & base & _ & _ & signature & input & ->).
    rewrite seq.catA in input. destruct (pop_condition _ _ input) as (stack' & c & -> & types).
    destruct (split_types _ _ _ types) as (below & args & -> & <- & <-).
    apply (calling _ _ ref ls below rest (Some c) j args results (words below ++ T.saved ls));
      [exact allowed|exact (proj2 (proj2 (proj2 frame)))|exact signature| | |].
    + unfold FunctionExecution.call_code,MemoryExecution.surround. rewrite !map_app, <- !app_assoc. reflexivity.
    + intros. rewrite !T.words_app, <- !app_assoc in stack.
      rewrite (indirect _ _ _ _ _ _ (word (VAL_int32 c)) _ (at_cursor _ _ _ _ _ _ (proj1 frame) here) stack),
        (proj1 (T.decoded _ _ _ index)). reflexivity.
    + intros. eapply resumed_call; [exact frame|exact nested|exact more|exact (proj2 after)|assumption].
Qed.

Theorem one_step f cfg :
  tc_return C = Some rs -> synced f cfg -> progress f cfg.
Proof.
  intros declared state. destruct state as
    [f ref ls vs instrs frame nested typed aligned|f cfg tail loaded here nonempty ready|f vs loaded last stack types small].
  - destruct aligned as [stack (tree & tail & corr & here & ctx)].
    destruct corr as [|op bs i rest xs ins linked|
      op results tree rest xs ys kind small inner linked|results yes no rest xs ys zs small left right linked].
    + apply finish_segment; try assumption. split; [assumption|].
      exists FunctionBridge.Done,tail. split; [constructor|now split].
    + exact (leaf_progress _ _ _ _ _ _ _ _ _ _ declared frame nested typed ins linked stack here ctx).
    + pose proof (block_tag_ok _ small) as valid.
      destruct kind as [->|[->| ->]].
      * exact (block_progress _ _ _ _ _ _ _ _ _ _ frame nested typed stack valid inner linked ctx here).
      * exact (loop_progress _ _ _ _ _ _ _ _ _ _ frame nested typed stack inner linked ctx here).
      * eapply if_progress; [exact frame|exact nested|exact typed|exact stack|exact here|].
        intros below c. exact (T.enter_if_short _ _ _ below _ _ _ _ _ _ _ _ c valid inner linked ctx here).
    + eapply if_progress; [exact frame|exact nested|exact typed|exact stack|exact here|].
      intros below c. exact (T.enter_if _ _ _ below _ _ _ _ _ _ _ _ _ _ c
        (block_tag_ok _ small) left right linked ctx here).
  - eapply continuing; [exact (fetch_control _ _ _ _ _ _ _ loaded here eq_refl)|apply rt_refl| |assumption].
    left. apply cursor; [exact loaded|exact (present _ _ _ here)|].
    change (pc f < pc f + 1). lia.
  - apply (completed _ _ (Some vs)); [|apply rt_refl|assumption].
    intros. now rewrite (end_step _ _ _ _ _ _ loaded last),stack.
Qed.

(* Every finite cut is either a still resumable state, or an exact
   prefix ending at the first return or trap. The result is independent
   of the store and any suspended callers for these instructions. *)
Theorem prefixes n f cfg :
  mode = single -> tc_return C = Some rs -> synced f cfg ->
  (exists g after, reduces cfg after /\ synced g after /\
    forall callers s, prefix all f callers s n g callers s) \/
  (exists k g result, k < n /\
    (match result with Some vs => map typeof vs = rs | None => True end) /\
    reduces cfg (finish result) /\
    forall callers s, prefix all f callers s k g callers s /\
      step_once all g callers s = complete result callers s).
Proof.
  intros closed declared. revert f cfg. induction n as [|n ih]; intros f cfg state.
  - left. exists f,cfg. split; [apply rt_refl|]. split; [exact state|intros; constructor].
  - destruct (one_step _ _ declared state) as [g after step reduced _ next|result stop reduced typed| |];
      try (rewrite closed in reduced; apply Reference.replay in reduced);
      try match goal with
        | H : calls mode = true |- _ => rewrite closed in H; discriminate
        | H : stateful mode = true |- _ => rewrite closed in H; discriminate
      end.
    + destruct (ih _ _ next) as [(h & last & more & ok & cut)|
        (k & h & result & within & typed & more & done)].
      * left. exists h,last. split; [eapply rt_trans; eassumption|]. split; [exact ok|].
        intros. econstructor; [apply step|apply cut].
      * right. exists (S k),h,result. split; [lia|]. split; [exact typed|].
        split; [eapply rt_trans; eassumption|]. intros callers s. destruct (done callers s) as [run end_step].
        split; [econstructor; [apply step|exact run]|exact end_step].
    + right. exists 0,f,result. split; [lia|]. split; [exact typed|]. split; [exact reduced|].
      intros. split; [constructor|apply stop].
Qed.
End Function.
End Instructions.

(* Local frames and pending control markers are independent of the
   current store. A callee may have changed it before control returns. *)
Lemma change_store mode bound all m body C rs w caller f cfg :
  synced mode bound all m body C rs w caller f cfg ->
  forall after, synced mode bound all m body C rs after caller f
    (let '(hs,_,frame,es) := cfg in (hs,after,frame,es)).
Proof.
  intros state. induction state; intros after.
  - eapply running; eassumption.
  - eapply pending_end; [eassumption|eassumption|eassumption|apply IHstate].
  - eapply pending_return; eassumption.
Qed.

Definition unbound (_ : nat) (_ : datatypes.instance) := True.

Definition agreement all m body C addr args rs (w : store_record) caller (cfg : config) (budget : fuel) :=
  let n := allowance m addr budget in
  let f := start addr (map word args) (result_tags rs) in
  (exists g after, reduces cfg after /\ synced single unbound all m body C rs w caller g after /\
    forall s, prefix all f [] s n g [] s /\
      run all addr (map word args) s budget = (Err (Exhausted,s),billed (fst budget) (snd budget) n)) \/
  (exists k result, k < n /\
    (match result with Some vs => map typeof vs = rs | None => True end) /\
    reduces cfg (tt,w,caller,FunctionExecution.result_code result) /\
    forall s, run all addr (map word args) s budget =
      (returned s result,billed (fst budget) (snd budget) (S k))).

Lemma charge_result all m addr xs ret s limit spent out left :
  let n := allowance m addr (limit,spent) in
  evaluate n all (start addr xs ret) [] s = (out,left) ->
  expected all m addr xs ret s (limit,spent) = (out,billed limit spent (n-left)).
Proof.
  intros n evaluated. unfold expected. fold n. rewrite evaluated. cbn [fst snd].
  rewrite (bill limit spent (n-left)). reflexivity.
Qed.

Lemma run_prefixes all m body C addr args rs w caller cfg initial budget :
  tc_return C = Some rs ->
  synced single unbound all m body C rs w caller (start addr (map word args) (result_tags rs)) initial ->
  reduces cfg initial ->
  (forall s, run all addr (map word args) s budget =
     expected all m addr (map word args) (result_tags rs) s budget) ->
  agreement all m body C addr args rs w caller cfg budget.
Proof.
  intros declared state enter entry. destruct budget as [limit spent].
  unfold agreement. cbn [fst snd]. set (n := allowance m addr (limit,spent)).
  destruct (prefixes single unbound _ _ _ _ _ _ _ n _ _ eq_refl declared state) as
    [(g & after & steps & next & run)|(k & g & result & enough & types & steps & done)].
  - left. exists g,after. split; [eapply rt_trans; eassumption|]. split; [assumption|].
    intros s. split; [apply run|]. rewrite entry.
    replace n with (n-0) at 1 by lia. apply charge_result.
    pose proof (resume_prefix _ _ _ _ _ _ _ _ (run [] s) 0) as cut.
    now rewrite Nat.add_0_r in cut.
  - right. exists k,result. split; [assumption|]. split; [assumption|].
    split; [eapply rt_trans; eassumption|]. intros s. rewrite entry.
    replace (S k) with (n - (n - S k)) by lia. apply charge_result. fold n.
    destruct (done [] s) as [run stop].
    replace n with (k + S (n - S k)) at 1 by lia.
    rewrite (resume_prefix _ _ _ _ _ _ _ _ run). cbn [evaluate]. rewrite stop.
    destruct result; reflexivity.
Qed.

Lemma return_arity addr args rs : FunctionTyping.small rs = true ->
  length rs = if returns (start addr args (result_tags rs)) then 1 else 0.
Proof. destruct rs as [|[] [|t ts]]; try discriminate; reflexivity. Qed.

Lemma initial_frame mode (bound : nat -> datatypes.instance -> Prop) all m addr id args rs groups tree instrs owner C w caller :
  nth_error all (fst addr) = Some m ->
  entry_body m (snd addr) id (map typeof args) rs groups tree ->
  corresponds tree instrs -> FunctionTyping.small rs = true ->
  let ts := TypingBridge.Indexed.flatten_groups groups in
  instantiation_spec.module_func_typing C
    (Build_module_func (Mk_typeidx id) ts instrs) (Tf (map typeof args) rs) ->
  forallb (supported mode) instrs = true -> bound (fst addr) owner ->
  synced mode bound all m (CodeSection.render groups tree)
    (FunctionTyping.function_context C (map typeof args) ts rs) rs w caller
    (start addr (map word args) (result_tags rs))
    (Instantiation.active_body w caller (FunctionExecution.callee_frame owner args ts) (length rs) instrs).
Proof.
  intros here body corr small ts [_ [_ typed]] allowed linked.
  apply (running mode bound _ _ _ _ _ _ _ _ _ [] [] instrs).
  - split; [split; [exact here|exact (proj2 (proj2 body))]|].
    split; [now apply return_arity|]. split; [|exact linked]. split.
    + change (map typeof (args ++ n_zeros ts) = map typeof args ++ ts).
      rewrite map_app. f_equal. apply type_preservation.n_zeros_typing.
    + exists [],(map word args). split; [apply FrameSteps.initial|apply LocalValues.initial_frame].
  - exact I.
  - now split.
  - exact (T.start_aligned _ _ corr).
Qed.

Theorem invoke all m addr id args rs groups tree instrs owner C :
  nth_error all (fst addr) = Some m ->
  entry_body m (snd addr) id (map typeof args) rs groups tree ->
  corresponds tree instrs -> FunctionTyping.small rs = true ->
  let ts := TypingBridge.Indexed.flatten_groups groups in
  instantiation_spec.module_func_typing C
    (Build_module_func (Mk_typeidx id) ts instrs) (Tf (map typeof args) rs) ->
  forallb (supported single) instrs = true ->
  forall (w : store_record) a caller budget,
    nth_error (s_funcs w) a = Some (FC_func_native owner (Tf (map typeof args) rs) ts instrs) ->
    agreement all m (CodeSection.render groups tree)
      (FunctionTyping.function_context C (map typeof args) ts rs) addr args rs w caller
      (tt,w,caller,seq.cat (v_to_e_list args) [AI_invoke a]) budget.
Proof.
  intros here body corr small ts typed allowed w a caller budget closure.
  destruct (start_call _ _ _ _ _ _ _ _ _ owner here body corr) as [_ [entry enter]].
  eapply run_prefixes; [reflexivity| |exact (enter w a caller closure)|intros s; exact (proj1 (entry s budget))].
  exact (initial_frame single unbound _ _ _ _ _ _ _ _ _ _ _ _ _ here body corr small typed allowed I).
Qed.

(* Neither termination nor an instruction trace is a premise. The same
   decoded body determines the typed program and all its metered cuts. *)
Theorem from_bytes input source extra name bindings i id sig :
  ModuleValidation.decode UnicodeNames.utf8 (bytes input) = Some (source,extra) ->
  nth_error (ModuleContext.declarations source) i = Some (id,sig) ->
  let m := guest name source extra bindings in
  exists tfs fs gs es ds fts defs ps rs groups tree instrs,
    let valid := seq.all (FunctionBridge.validate tfs fs gs (ModuleValidation.imported source)
      (ModuleValidation.tabs source) (ModuleValidation.mems source) fts) defs in
    let ts := TypingBridge.Indexed.flatten_groups groups in
    sig = TypingBridge.Indexed.tags_of (Tf ps rs) /\
    entry_body m i id ps rs groups tree /\
    corresponds tree instrs /\
    nth_error fs i = Some (Build_module_func (Mk_typeidx id) ts instrs) /\
    (valid = true <-> exists ins outs,
      instantiation_spec.module_typing (ModuleValidation.build source tfs fs gs es ds extra) ins outs) /\
    (valid = true -> forallb (supported single) instrs = true ->
      exists C, forall all j args owner (w : store_record) a caller budget,
        nth_error all j = Some m -> map typeof args = ps ->
        nth_error (s_funcs w) a = Some (FC_func_native owner (Tf ps rs) ts instrs) ->
        agreement all m (CodeSection.render groups tree) C (j,i) args rs w caller
          (tt,w,caller,seq.cat (v_to_e_list args) [AI_invoke a]) budget).
Proof.
  intros decoded hit m.
  destruct (decoded_entry _ _ _ name bindings _ _ _ decoded hit) as
    (tfs & fs & gs & es & ds & fts & defs & ps & rs & groups & tree & instrs &
      checked & same & typed & small & found & corr & body).
  exists tfs,fs,gs,es,ds,fts,defs,ps,rs,groups,tree,instrs.
  do 5 (split; [assumption|]).
  intros valid allowed.
  destruct (proj1 checked valid) as (ins & outs & module_ok).
  destruct (function_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ module_ok typed found) as [C legal].
  exists (FunctionTyping.function_context C ps (TypingBridge.Indexed.flatten_groups groups) rs).
  intros all j args owner w a caller budget installed <- closure.
  exact (invoke all m (j,i) id args rs groups tree instrs owner C installed body corr small legal
    allowed w a caller budget closure).
Qed.

Print Assumptions one_step.
Print Assumptions from_bytes.
