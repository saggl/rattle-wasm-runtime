(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem typing interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ControlExecution
  HostExecution MeteredCalls EntryExecution StructuredExecution.
From Proof Require MemoryExecution FunctionExecution CallDispatch.
Import ListNotations interpreter_func.EmptyHost.
Local Notation words := ControlTargets.words.
Local Notation word := GlobalValues.word.
Local Notation surround := MemoryExecution.surround.
Local Notation reduces := (reduce_trans (host_instance:=host_instance)).
Local Notation config := (unit * store_record * datatypes.frame * list administrative_instruction)%type.
Local Notation address_of := ImportResolution.FunctionAddresses.address.
Local Notation tags := TypingBridge.Indexed.tags_of.
Local Opaque Nat.pow.

(* A program relates module-local function addresses to installed
   WasmCert closures. Cycles are allowed. Its hypotheses concern only
   signatures, definitions, and the initial table and import bindings. *)
Definition program := (nat * nat) -> nat -> function_type -> Prop.

Section Installed.
Variable all : list instance.
Variable s : store.
Variable w : store_record.
Variable defined : program.

Definition table_entry m k :=
  match table (refs m) with
  | None => None
  | Some t => StoreViews.table_lookup (entries s) (fst (fst t)) k None
  end.

Definition bindings_match m C index owner :=
  (forall j tf, nth_error (tc_func_t C) j = Some tf ->
    exists a, nth_error (inst_funcs owner) j = Some a /\
      defined (address_of index (functions (refs m)) j) a tf) /\
  inst_types owner = tc_types_t C /\ types m = map tags (tc_types_t C) /\
  forall c, let k := Wasm_int.nat_of_uint i32m c in
    let element := CallDispatch.element (MemoryExecution.layout w) (Build_frame [] owner) c in
    match table_entry m k with
    | None => element = None
    | Some addr => exists a tf, element = Some a /\ defined addr a tf
    end.

Definition installed addr a tf :=
  let '(Tf ps rs) := tf in
  exists m id groups tree instrs owner C,
    let ts := TypingBridge.Indexed.flatten_groups groups in
    nth_error all (fst addr) = Some m /\
    entry_body m (snd addr) id ps rs groups tree /\
    corresponds tree instrs /\ FunctionTyping.small rs = true /\
    instantiation_spec.module_func_typing C
      (Build_module_func (Mk_typeidx id) ts instrs) (Tf ps rs) /\
    forallb (supported true) instrs = true /\
    nth_error (s_funcs w) a = Some (FC_func_native owner tf ts instrs) /\
    bindings_match m C (fst addr) owner.

Definition closed := forall addr a tf, defined addr a tf -> installed addr a tf.

Lemma registered addr a tf :
  installed addr a tf ->
  signature all addr = Some (tags tf) /\
  exists closure, nth_error (s_funcs w) a = Some closure /\ cl_type closure = tf.
Proof.
  destruct tf as [ps rs].
  intros (m & id & groups & tree & body & owner & C & here & [decl _] & _ & _ & _ & _ & found & _).
  split; [unfold signature; now rewrite here,decl|]. eexists. split; [exact found|reflexivity].
Qed.

Lemma checked_type addr expected actual :
  signature all addr = Some (tags actual) ->
  MeteredCalls.matches all addr (tags expected) = eqtype.eq_op expected actual.
Proof.
  intros sig. unfold MeteredCalls.matches. rewrite sig. apply ImportResolution.signature_agrees.
Qed.

Lemma lookup_entry m index j c tf :
  nth_error (types m) j = Some (tags tf) ->
  pick all m index (Some c) j s =
    match table_entry m (Wasm_int.nat_of_uint i32m c) with
    | None => None
    | Some addr => if MeteredCalls.matches all addr (tags tf) then Some addr else None
    end.
Proof.
  intros sig. unfold pick,resolve,table_entry.
  rewrite Nat.mod_small by exact (NumericSteps.bits_bound (VAL_int32 c)).
  destruct (table (refs m)) as [[[owner size] limit]|]; [|reflexivity].
  rewrite latest, sig. destruct (StoreViews.table_lookup _ _ _ _); reflexivity.
Qed.

Lemma resolve_call m C index ref selector j tf :
  closed -> bindings_match m C index (f_inst ref) ->
  call_type C selector j = Some tf ->
  match pick all m index selector j s with
  | None => exists c, selector = Some c /\ CallDispatch.rejected (MemoryExecution.layout w) ref c j
  | Some addr => exists a, defined addr a tf /\
      forall closure, cl_type closure = tf ->
        CallDispatch.resolves (MemoryExecution.layout w) ref selector j a closure
  end.
Proof.
  intros ready [direct [types_ok [sigs slots]]] typed.
  destruct selector as [c|].
  - assert (tag : nth_error (types m) j = Some (tags tf))
      by (rewrite sigs,nth_error_map; unfold call_type in typed; now rewrite typed).
    assert (reference : nth_error (inst_types (f_inst ref)) j = Some tf)
      by (rewrite types_ok; exact typed).
    rewrite (lookup_entry m index j c tf tag). specialize (slots c).
    cbn zeta in slots. destruct (table_entry m (Wasm_int.nat_of_uint i32m c)) as [addr|].
    + destruct slots as (a & actual & hit & bound).
      destruct (registered _ _ _ (ready _ _ _ bound)) as [sig (closure & found & same)].
      rewrite (checked_type _ _ _ sig).
      destruct (@ssrbool.idP (eqtype.eq_op tf actual)) as [equal|different].
      * apply (ssrbool.elimT eqtype.eqP) in equal. rewrite <- equal in bound.
        exists a. split; [exact bound|]. intros other ty. split; [exact hit|now rewrite ty].
      * exists c. split; [reflexivity|]. eapply CallDispatch.wrong_type with (a:=a) (closure:=closure).
        -- exact hit.
        -- exact found.
        -- rewrite reference,same. intros [= eq]. apply different. apply (ssrbool.introT eqtype.eqP). exact eq.
    + exists c. split; [reflexivity|]. apply CallDispatch.no_element. exact slots.
  - destruct (direct j tf typed) as (a & hit & bound).
    exists a. split; [exact bound|]. intros. exact hit.
Qed.

Definition active caller rs f cfg :=
  exists m body C, tc_return C = Some rs /\
    synced true (bindings_match m C) all m body C rs w caller f cfg.

Lemma enter_active m addr id args rs groups tree instrs owner C caller :
  nth_error all (fst addr) = Some m ->
  entry_body m (snd addr) id (map typeof args) rs groups tree ->
  corresponds tree instrs -> FunctionTyping.small rs = true ->
  let ts := TypingBridge.Indexed.flatten_groups groups in
  instantiation_spec.module_func_typing C
    (Build_module_func (Mk_typeidx id) ts instrs) (Tf (map typeof args) rs) ->
  forallb (supported true) instrs = true -> bindings_match m C (fst addr) owner ->
  active caller rs (start addr (map word args) (result_tags rs))
    (Instantiation.active_body w caller (FunctionExecution.callee_frame owner args ts) (length rs) instrs).
Proof.
  intros here body corr small ts typed enabled bound.
  exists m,(CodeSection.render groups tree),(FunctionTyping.function_context C (map typeof args) ts rs).
  split; [reflexivity|].
  exact (initial_frame true (bindings_match m C) _ _ _ _ _ _ _ _ _ _ _ _ _
    here body corr small typed enabled bound).
Qed.

(* Suspended local frames are contexts around the current configuration.
   Each continuation takes all well-typed returns of its callee. *)
Variable root : datatypes.frame.
Variable outputs : result_type.

Inductive callers : list activation -> datatypes.frame -> result_type -> (config -> config) -> Prop :=
| top : callers [] root outputs (fun cfg => cfg)
| push saved prev ref results caller rs plug ls below rest :
    callers prev caller rs plug ->
    (forall vs, map typeof vs = results ->
     active caller rs (update saved (words vs ++ operands saved))
       (body_at w caller ref (length rs) ls (surround (below ++ vs) [] rest))) ->
    callers (saved::prev) ref results
      (fun cfg => plug (FunctionExecution.suspended caller (length rs) ls below rest cfg)).

Lemma lift prev caller rs plug x y :
  callers prev caller rs plug -> reduces x y -> reduces (plug x) (plug y).
Proof.
  intros suspended. revert x y. induction suspended; intros x y steps; [exact steps|].
  apply IHsuspended. now apply FunctionExecution.lift_steps.
Qed.

Lemma propagate prev caller rs plug :
  callers prev caller rs plug ->
  reduces (plug (tt,w,caller,[AI_trap])) (tt,w,root,[AI_trap]).
Proof.
  intros suspended. induction suspended as
    [|saved prev ref results caller rs plug ls below rest resume ih next].
  - apply rt_refl.
  - eapply rt_trans; [|exact ih]. eapply lift; [exact resume|]. apply unwind.
Qed.

Lemma restore caller ref n ls below rest vs :
  FunctionExecution.suspended caller n ls below rest (tt,w,ref,v_to_e_list vs) =
  body_at w caller ref n ls (surround (below ++ vs) [] rest).
Proof.
  unfold body_at,MemoryExecution.surround. rewrite map_app, <- app_assoc.
  replace (map BI_const below ++ map BI_const vs ++ [] ++ rest)
    with (surround below (map BI_const vs) rest) by reflexivity.
  rewrite <- MemoryExecution.surround_code,constants. reflexivity.
Qed.

Definition live f prev cfg :=
  exists caller rs current plug, callers prev caller rs plug /\
    active caller rs f current /\ cfg = plug current.

Inductive advance (f : activation) prev before : Prop :=
| more g saved after :
    step_once all f prev s = More g saved s ->
    reduces before after -> live g saved after -> advance f prev before
| finish result :
    step_once all f prev s = Done (FrameExecution.returned s result) ->
    reduces before (tt,w,root,FunctionExecution.result_code result) ->
    (match result with Some vs => map typeof vs = outputs | None => True end) ->
    advance f prev before
| depth :
    length prev = 1023 -> step_once all f prev s = Done (Err (Exhausted,s)) ->
    advance f prev before.

Lemma settle f prev before caller rs plug result :
  callers prev caller rs plug ->
  step_once all f prev s = complete result prev s ->
  reduces before (plug (tt,w,caller,FunctionExecution.result_code result)) ->
  (match result with Some vs => map typeof vs = rs | None => True end) ->
  advance f prev before.
Proof.
  intros suspended step reduced typed. destruct result as [vs|].
  - destruct suspended as [|saved prev ref results caller rs plug ls below rest resume next].
    + apply (finish _ _ _ (Some vs)); assumption.
    + eapply more; [exact step|exact reduced|].
      exists caller,rs. eexists. exists plug. split; [exact resume|]. split; [exact (next vs typed)|].
      cbn [FunctionExecution.result_code]. now rewrite restore.
  - apply (finish _ _ _ None); [exact step| |exact I].
    eapply rt_trans; [exact reduced|]. now apply (propagate prev caller rs).
Qed.

Lemma dispatch_trap caller ref n ls below rest args c j :
  CallDispatch.rejected (MemoryExecution.layout w) ref c j ->
  reduces (body_at w caller ref n ls
    (surround below (FunctionExecution.call_code args (Some c) j) rest))
    (tt,w,caller,[AI_trap]).
Proof.
  intros bad. unfold FunctionExecution.call_code, MemoryExecution.surround.
  rewrite app_nil_r, <- app_assoc.
  replace (map BI_const below ++ map BI_const args ++ CallDispatch.call_instruction (Some c) j ++ rest)
    with (surround (below ++ args) (CallDispatch.call_instruction (Some c) j) rest)
    by (unfold MemoryExecution.surround; now rewrite map_app, <- app_assoc).
  apply FunctionExecution.lift_trap. apply rt_step. exact (CallDispatch.rejected_step _ _ _ _ bad).
Qed.

Lemma dispatch_step caller ref n ls below rest args selector j a results ts instrs owner :
  let closure := FC_func_native owner (Tf (map typeof args) results) ts instrs in
  CallDispatch.resolves (MemoryExecution.layout w) ref selector j a closure ->
  nth_error (s_funcs w) a = Some closure ->
  reduces (body_at w caller ref n ls (surround below (FunctionExecution.call_code args selector j) rest))
    (FunctionExecution.suspended caller n ls below rest
      (Instantiation.active_body w ref (FunctionExecution.callee_frame owner args ts) (length results) instrs)).
Proof.
  intros closure resolved found.
  unfold body_at. rewrite <- MemoryExecution.surround_code.
  apply (FunctionExecution.lift_steps caller n ls below rest
    (tt,w,ref,to_e_list (FunctionExecution.call_code args selector j))).
  eapply FunctionExecution.call_steps; [exact resolved|exact found|apply rt_refl].
Qed.

Theorem step f prev before :
  closed -> length prev <= 1023 -> live f prev before -> advance f prev before.
Proof.
  intros ready depth_ok (caller & rs & cfg & plug & suspended & (m & body & C & declared & state) & ->).
  destruct (one_step _ _ _ _ _ _ _ _ _ _ _ declared state) as
    [g after move reduced next|result stop reduced typed|
     ref ls below rest selector j args results tail enabled bound signature -> call resume].
  - eapply more; [exact (move prev s)|exact (lift _ _ _ _ _ _ suspended reduced)|].
    exists caller,rs,after,plug. split; [assumption|]. split; [|reflexivity].
    exists m,body,C. now split.
  - eapply settle; [exact suspended|apply stop|exact (lift _ _ _ _ _ _ suspended reduced)|assumption].
  - specialize (call prev s).
    pose proof (resolve_call _ _ _ _ _ _ _ ready bound signature) as dispatch.
    destruct (pick all m (fst (address f)) selector j s) as [addr|] eqn:selected.
    + destruct dispatch as (a & provided & resolves).
      destruct (ready _ _ _ provided) as
        (target & id & groups & tree & instrs & owner & ctx & here & entry & corr & small &
         legal & allowed & found & linked).
      rewrite (enter_call all addr target id _ _ (continued f (words args ++ tail) (locals f))
        (map word args) tail prev s
        here (proj1 entry) ltac:(cbn [TypingBridge.Indexed.tags_of]; now rewrite !map_length) eq_refl) in call.
      destruct (Nat.ltb (length prev) 1023) eqn:ok.
      * set (ts := TypingBridge.Indexed.flatten_groups groups).
        pose proof (resolves (FC_func_native owner (Tf (map typeof args) results) ts instrs) eq_refl)
          as resolved.
        pose proof (dispatch_step caller ref (length rs) ls below rest args selector j a results
          ts instrs owner resolved found) as reduction.
        eapply more; [exact call|exact (lift _ _ _ _ _ _ suspended reduction)|].
        exists ref,results,
          (Instantiation.active_body w ref
            (FunctionExecution.callee_frame owner args (TypingBridge.Indexed.flatten_groups groups))
            (length results) instrs),
          (fun cfg => plug (FunctionExecution.suspended caller (length rs) ls below rest cfg)).
        split.
        -- apply push; [exact suspended|]. intros vs types. exists m,body,C.
           split; [assumption|exact (resume vs types)].
        -- split; [|reflexivity].
           exact (enter_active _ _ _ _ _ _ _ _ _ _ _ here entry corr small legal allowed linked).
      * apply depth; [apply Nat.ltb_ge in ok; lia|assumption].
    + destruct dispatch as (c & -> & rejected).
      apply (finish _ _ _ None); [exact call| |exact I].
      eapply rt_trans; [|exact (propagate _ _ _ _ suspended)].
      exact (lift _ _ _ _ _ _ suspended (dispatch_trap _ _ _ _ _ _ _ _ _ rejected)).
Qed.

Lemma preserve_prefix n f prev g saved final :
  closed -> prefix all f prev s n g saved final -> length prev <= 1023 ->
  forall before, live f prev before ->
  final = s /\ exists after, reduces before after /\ live g saved after.
Proof.
  intros ready run. remember s as initial eqn:same in run.
  induction run as [f prev state|f prev state g callers t n last saved final move run ih];
    intros bound before active; subst state.
  - split; [reflexivity|]. exists before. split; [apply rt_refl|assumption].
  - destruct (step _ _ _ ready bound active) as
      [other stack after actual reduced next|result stop _ _|_ stop]; try congruence.
    rewrite actual in move. injection move as -> -> <-.
    pose proof (proj1 (step_safe all f prev s)) as ok. rewrite actual in ok.
    destruct (ih eq_refl (proj2 ok bound) after next) as [-> (cfg & steps & more)].
    split; [reflexivity|]. exists cfg. split; [eapply rt_trans; eassumption|assumption].
Qed.

Definition cut f n initial :=
  exists g saved cfg, prefix all f [] s n g saved s /\ live g saved cfg /\ reduces initial cfg.

Definition conclusion f n initial out left :=
  (out = Err (Exhausted,s) /\ left = 0 /\ cut f n initial) \/
  (exists k g saved cfg, n = S k + left /\ prefix all f [] s k g saved s /\
    live g saved cfg /\ reduces initial cfg /\ step_once all g saved s = Done out /\
    ((length saved = 1023 /\ out = Err (Exhausted,s)) \/
     (exists result, out = FrameExecution.returned s result /\
       (match result with Some vs => map typeof vs = outputs | None => True end) /\
       reduces cfg (tt,w,root,FunctionExecution.result_code result)))).

Theorem execution f n initial first out left :
  closed -> live f [] first -> reduces initial first ->
  evaluate n all f [] s = (out,left) -> conclusion f n initial out left.
Proof.
  intros ready active entered eval.
  destruct (accounting _ _ _ _ _ _ _ eval) as
    [[-> (g & saved & final & run & ->)]|(k & g & saved & final & used & run & stop)].
  - destruct (preserve_prefix _ _ _ _ _ _ ready run (Nat.le_0_l _) _ active) as
      [-> (after & steps & next)].
    left. split; [reflexivity|]. split; [reflexivity|].
    exists g,saved,after. split; [assumption|]. split; [assumption|]. eapply rt_trans; eassumption.
  - destruct (preserve_prefix _ _ _ _ _ _ ready run (Nat.le_0_l _) _ active) as
      [-> (after & steps & next)].
    right. exists k,g,saved,after. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [eapply rt_trans; eassumption|]. split; [assumption|].
    pose proof (proj1 (prefix_bound _ _ _ _ _ _ _ _ run (Nat.le_0_l _))) as limit.
    destruct (step _ _ _ ready limit next) as
      [last prev ended more _ _|result done reduced typed|depth exhausted]; [congruence| |].
    + right. exists result. split; [congruence|now split].
    + left. split; [exact depth|congruence].
Qed.

(* Both the call-depth cutoff and a live fuel cut report Exhausted.
   Only the former costs a final step, with 1,023 suspended callers. *)
Definition agreement m addr a args budget :=
  let n := allowance m addr budget in
  let f := start addr (map word args) (result_tags outputs) in
  let initial := (tt,w,root,seq.cat (v_to_e_list args) [AI_invoke a]) in
  exists out left, left <= n /\
    run all addr (map word args) s budget = (out,billed (fst budget) (snd budget) (n-left)) /\
    conclusion f n initial out left.

Theorem invoke m addr a args budget :
  closed -> nth_error all (fst addr) = Some m ->
  defined addr a (Tf (map typeof args) outputs) ->
  agreement m addr a args budget.
Proof.
  intros ready loaded provided.
  destruct (ready _ _ _ provided) as
    (guest & id & groups & tree & body & owner & C & here & entry & corr & small &
     legal & allowed & found & linked).
  rewrite loaded in here. injection here as <-.
  destruct (start_call _ _ _ _ _ _ _ _ _ owner loaded entry corr) as [_ [started entered]].
  pose proof (enter_active _ _ _ _ _ _ _ _ _ _ root loaded entry corr small legal allowed linked) as local.
  destruct budget as [limit spent]. unfold agreement. cbn [fst snd].
  set (n := allowance m addr (limit,spent)).
  set (f := start addr (map word args) (result_tags outputs)).
  destruct (evaluate n all f [] s) as [out left] eqn:eval.
  exists out,left. split.
  - destruct (accounting _ _ _ _ _ _ _ eval) as [[-> _]|(k & g & saved & final & used & _)]; lia.
  - split.
    + rewrite (proj1 (started s (limit,spent))). now apply charge_result.
    + eapply execution; [exact ready| |exact (entered w a root found)|exact eval].
      exists root,outputs. eexists. exists (fun cfg => cfg).
      split; [constructor|]. split; [exact local|reflexivity].
Qed.
End Installed.

Print Assumptions step.
Print Assumptions invoke.
