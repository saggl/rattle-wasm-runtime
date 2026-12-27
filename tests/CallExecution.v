(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem typing interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ControlExecution
  HostExecution MeteredCalls EntryExecution StructuredExecution.
From Proof Require StateAccess StateExecution StoreEffects MemoryExecution FunctionExecution CallDispatch.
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
Variable mutable : bool.

Local Notation mode := (linked_scope mutable).
Local Notation layout := MemoryExecution.layout.
Local Notation maxima state := (map StoreEffects.maximum (memories state)).

(* In the store-free fragment no relation between initial stores is
   needed. With state enabled, each live cut also carries the resource
   invariant and agreement on bytes and global values. *)
Definition initial_stores :=
  mutable = true -> StateAccess.agrees s w /\ Forall StoreEffects.valid (memories s) /\
    forall limit bytes, output s = Some (limit,bytes) -> length bytes <= limit.

Definition participates m :=
  exists addr a tf, defined addr a tf /\ nth_error all (fst addr) = Some m.

(* Only modules supplying functions of this program contribute bindings.
   In particular, an unrelated installed module grants no access. *)
Definition confined t :=
  (forall j, (forall m, participates m -> forall max, memory (refs m) <> Some (j,max)) ->
    nth_error (memories t) j = nth_error (memories s) j) /\
  (forall j, (forall m, participates m -> forall tag mut, ~ In (j,tag,mut) (global_refs (refs m))) ->
    nth_error (globals t) j = nth_error (globals s) j).

Lemma confine m t state :
  participates m -> confined t -> StateExecution.outside m t state -> confined state.
Proof.
  intros member [memories globals] [memory_step global_step]. split; intros j apart.
  - rewrite (memory_step j (apart m member)). now apply memories.
  - rewrite (global_step j (apart m member)). now apply globals.
Qed.

Record coupled (t : store) (u : store_record) := Coupled {
  isolation : confined t;
  fixed_layout : layout u = layout w;
  fixed_entries : entries t = entries s;
  fixed_output : output t = output s;
  matching : mutable = true -> protected all s t /\ StateAccess.agrees t u;
  unchanged : mutable = false -> t = s /\ u = w
}.

Lemma begin : initial_stores -> coupled s w.
Proof.
  intros ok. constructor; try reflexivity; [unfold confined; auto| |auto]. intros enabled.
  destruct (ok enabled) as (same & good & channel).
  split; [split; [now apply StoreEffects.initial|auto]|assumption].
Qed.

Lemma changed f prev t u g state after :
  mutable = true -> coupled t u ->
  step_once all f prev t = More g prev state ->
  StateAccess.agrees state after -> layout after = layout u ->
  output state = output t -> confined state -> coupled state after.
Proof.
  intros enabled before move same stable channel private.
  pose proof (proj2 (step_safe all f prev t) s (proj1 (matching _ _ before enabled))) as safe.
  rewrite move in safe. cbn [MeteredCalls.after] in safe.
  constructor.
  - exact private.
  - now rewrite stable,(fixed_layout _ _ before).
  - exact (StoreEffects.tables_fixed _ _ (proj1 safe)).
  - now rewrite channel,(fixed_output _ _ before).
  - auto.
  - congruence.
Qed.

Definition table_entry m k :=
  match table (refs m) with
  | None => None
  | Some t => StoreViews.table_lookup (entries s) (fst (fst t)) k None
  end.

Definition bindings_match m C index owner :=
  (mutable = true -> StateExecution.links (maxima s) (layout w) m owner (tc_global C) (tc_memory C)) /\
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
    forallb (supported mode) instrs = true /\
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
  intros ready [_ [direct [types_ok [sigs slots]]]] typed.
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

Definition active (u : store_record) caller rs f cfg :=
  exists m body C, participates m /\ tc_return C = Some rs /\
    synced mode (bindings_match m C) all m body C rs u caller f cfg.

Lemma enter_active u m addr id args rs groups tree instrs owner C caller :
  participates m -> nth_error all (fst addr) = Some m ->
  entry_body m (snd addr) id (map typeof args) rs groups tree ->
  corresponds tree instrs -> FunctionTyping.small rs = true ->
  let ts := TypingBridge.Indexed.flatten_groups groups in
  instantiation_spec.module_func_typing C
    (Build_module_func (Mk_typeidx id) ts instrs) (Tf (map typeof args) rs) ->
  forallb (supported mode) instrs = true -> bindings_match m C (fst addr) owner ->
  active u caller rs (start addr (map word args) (result_tags rs))
    (Instantiation.active_body u caller (FunctionExecution.callee_frame owner args ts) (length rs) instrs).
Proof.
  intros member here body corr small ts typed enabled bound.
  exists m,(CodeSection.render groups tree),(FunctionTyping.function_context C (map typeof args) ts rs).
  split; [exact member|]. split; [reflexivity|].
  exact (initial_frame mode (bindings_match m C) _ _ _ _ _ _ _ _ _ _ _ _ _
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
    (forall (u : store_record) vs, map typeof vs = results ->
     active u caller rs (update saved (words vs ++ operands saved))
       (body_at u caller ref (length rs) ls (surround (below ++ vs) [] rest))) ->
    callers (saved::prev) ref results
      (fun cfg => plug (FunctionExecution.suspended caller (length rs) ls below rest cfg)).

Lemma lift prev caller rs plug x y :
  callers prev caller rs plug -> reduces x y -> reduces (plug x) (plug y).
Proof.
  intros suspended. revert x y. induction suspended; intros x y steps; [exact steps|].
  apply IHsuspended. now apply FunctionExecution.lift_steps.
Qed.

Lemma propagate (u : store_record) prev caller rs plug :
  callers prev caller rs plug ->
  reduces (plug (tt,u,caller,[AI_trap])) (tt,u,root,[AI_trap]).
Proof.
  intros suspended. induction suspended as
    [|saved prev ref results caller rs plug ls below rest resume ih next].
  - apply rt_refl.
  - eapply rt_trans; [|exact ih]. eapply lift; [exact resume|]. apply unwind.
Qed.

Lemma restore (u : store_record) caller ref n ls below rest vs :
  FunctionExecution.suspended caller n ls below rest (tt,u,ref,v_to_e_list vs) =
  body_at u caller ref n ls (surround (below ++ vs) [] rest).
Proof.
  unfold body_at,MemoryExecution.surround. rewrite map_app, <- app_assoc.
  replace (map BI_const below ++ map BI_const vs ++ [] ++ rest)
    with (surround below (map BI_const vs) rest) by reflexivity.
  rewrite <- MemoryExecution.surround_code,constants. reflexivity.
Qed.

Definition live u f prev cfg :=
  exists caller rs current plug, callers prev caller rs plug /\
    active u caller rs f current /\ cfg = plug current.

Section Current.
Variable t : store.
Variable u : store_record.
Hypothesis paired : coupled t u.

Inductive advance (f : activation) prev before : Prop :=
| more g saved state final after :
    step_once all f prev t = More g saved state -> coupled state final ->
    reduces before after -> live final g saved after -> advance f prev before
| finish result :
    step_once all f prev t = Done (FrameExecution.returned t result) ->
    reduces before (tt,u,root,FunctionExecution.result_code result) ->
    (match result with Some vs => map typeof vs = outputs | None => True end) ->
    advance f prev before
| depth :
    length prev = 1023 -> step_once all f prev t = Done (Err (Exhausted,t)) ->
    advance f prev before.

Lemma settle f prev before caller rs plug result :
  callers prev caller rs plug ->
  step_once all f prev t = complete result prev t ->
  reduces before (plug (tt,u,caller,FunctionExecution.result_code result)) ->
  (match result with Some vs => map typeof vs = rs | None => True end) ->
  advance f prev before.
Proof.
  intros suspended step reduced typed. destruct result as [vs|].
  - destruct suspended as [|saved prev ref results caller rs plug ls below rest resume next].
    + apply (finish _ _ _ (Some vs)); assumption.
    + eapply more; [exact step|exact paired|exact reduced|].
      exists caller,rs. eexists. exists plug. split; [exact resume|]. split; [exact (next u vs typed)|].
      cbn [FunctionExecution.result_code]. now rewrite restore.
  - apply (finish _ _ _ None); [exact step| |exact I].
    eapply rt_trans; [exact reduced|]. now apply (propagate u prev caller rs).
Qed.

Lemma dispatch_trap caller ref n ls below rest args c j :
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

Lemma dispatch_step caller ref n ls below rest args selector j a results ts instrs owner :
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

Theorem step f prev before :
  closed -> length prev <= 1023 -> live u f prev before -> advance f prev before.
Proof.
  intros ready depth_ok (caller & rs & cfg & plug & suspended & (m & body & C & member & declared & state) & ->).
  destruct (one_step _ _ _ _ _ _ _ _ _ _ _ declared state) as
    [g after move reduced next|result stop reduced typed|
     ref ls below rest selector j args results tail enabled bound signature -> call resume|
     ref ls vs rest op bs i ts enabled bound -> fetched ins typed stack resume].
  - eapply more; [exact (move prev t)|exact paired|exact (lift _ _ _ _ _ _ suspended reduced)|].
    exists caller,rs,after,plug. split; [assumption|]. split; [|reflexivity].
    exists m,body,C. auto.
  - eapply settle; [exact suspended|apply stop|exact (lift _ _ _ _ _ _ suspended reduced)|assumption].
  - specialize (call prev t).
    assert (chosen : pick all m (fst (address f)) selector j t =
                     pick all m (fst (address f)) selector j s).
    { unfold pick. now rewrite (fixed_entries _ _ paired). }
    rewrite chosen in call.
    pose proof (resolve_call _ _ _ _ _ _ _ ready bound signature) as dispatch.
    destruct (pick all m (fst (address f)) selector j s) as [addr|] eqn:selected.
    + destruct dispatch as (a & provided & resolves).
      destruct (ready _ _ _ provided) as
        (target & id & groups & tree & instrs & owner & ctx & here & entry & corr & small &
         legal & allowed & found & linked).
      assert (funcs : s_funcs u = s_funcs w)
        by exact (f_equal MemoryExecution.functions_of (fixed_layout _ _ paired)).
      rewrite <- funcs in found.
      rewrite (enter_call all addr target id _ _ (continued f (words args ++ tail) (locals f))
        (map word args) tail prev t
        here (proj1 entry) ltac:(cbn [TypingBridge.Indexed.tags_of]; now rewrite !map_length) eq_refl) in call.
      destruct (Nat.ltb (length prev) 1023) eqn:ok.
      * set (ts := TypingBridge.Indexed.flatten_groups groups).
        pose proof (resolves (FC_func_native owner (Tf (map typeof args) results) ts instrs) eq_refl)
          as resolved.
        rewrite <- (fixed_layout _ _ paired) in resolved.
        pose proof (dispatch_step caller ref (length rs) ls below rest args selector j a results
          ts instrs owner resolved found) as reduction.
        eapply more; [exact call|exact paired|exact (lift _ _ _ _ _ _ suspended reduction)|].
        exists ref,results,
          (Instantiation.active_body u ref
            (FunctionExecution.callee_frame owner args (TypingBridge.Indexed.flatten_groups groups))
            (length results) instrs),
          (fun cfg => plug (FunctionExecution.suspended caller (length rs) ls below rest cfg)).
        split.
        -- apply push; [exact suspended|]. intros after vs types. exists m,body,C. split; [exact member|].
           split; [assumption|].
           exact (change_store _ _ _ _ _ _ _ _ _ _ _ (resume vs types) after).
        -- split; [|reflexivity].
           assert (guest : participates target).
           { exists addr,a,(Tf (map typeof args) results). now split. }
           exact (enter_active u _ _ _ _ _ _ _ _ _ _ _ guest here entry corr small legal allowed linked).
      * apply depth; [apply Nat.ltb_ge in ok; lia|assumption].
    + destruct dispatch as (c & -> & rejected).
      rewrite <- (fixed_layout _ _ paired) in rejected.
      apply (finish _ _ _ None); [exact call| |exact I].
      eapply rt_trans; [|exact (propagate u _ _ _ _ suspended)].
      exact (lift _ _ _ _ _ _ suspended (dispatch_trap _ _ _ _ _ _ _ _ _ rejected)).
  - change (mutable = true) in enabled.
    destruct (matching _ _ paired enabled) as [[safe _] same].
    assert (ready_here : StateExecution.ready t u m ref (context_at C rs ls)).
    { unfold StateExecution.ready. rewrite (StoreEffects.ceilings _ _ safe),(fixed_layout _ _ paired).
      exact (proj1 bound enabled). }
    destruct (StateExecution.execute _ _ _ _ _ _ _ _ _ _ _ _ _ same
      (StoreEffects.sound _ _ safe) ready_here fetched ins typed stack) as
      [(state' & final & us & updated & stable & channel & types & move & reduced)|(trap & reduced)].
    + pose proof (StateExecution.isolation all m f prev t _ _ op bs i s u ref _ _ _ safe
        ready_here fetched ins typed (move prev)) as outside.
      pose proof (confine _ _ _ member (isolation _ _ paired) outside) as private.
      eapply more; [exact (move prev)|
        exact (changed _ _ _ _ _ _ _ enabled paired (move prev) updated stable channel private)|
        exact (lift _ _ _ _ _ _ suspended (reduced caller (length rs) ls rest))|].
      exists caller,rs. eexists. exists plug. split; [exact suspended|]. split; [|reflexivity].
      exists m,body,C. split; [exact member|]. split; [assumption|].
      exact (change_store _ _ _ _ _ _ _ _ _ _ _ (resume us types) final).
    + apply (finish _ _ _ None); [exact (trap prev)| |exact I].
      eapply rt_trans; [|exact (propagate u _ _ _ _ suspended)].
      exact (lift _ _ _ _ _ _ suspended (reduced caller (length rs) ls rest)).
Qed.
End Current.

Lemma preserve_prefix n f prev t g saved final :
  closed -> prefix all f prev t n g saved final -> length prev <= 1023 ->
  forall u before, coupled t u -> live u f prev before ->
  exists last after, coupled final last /\ reduces before after /\ live last g saved after.
Proof.
  intros ready run. induction run as
    [f prev state|f prev state g callers t n last saved final move run ih];
    intros bound u before same active.
  - exists u,before. split; [assumption|]. split; [apply rt_refl|assumption].
  - destruct (step state u same _ _ _ ready bound active) as
      [other stack next final' after actual agrees reduced live'|result stop _ _|_ stop]; try congruence.
    rewrite actual in move. injection move as -> -> ->.
    pose proof (proj1 (step_safe all f prev state)) as ok. rewrite actual in ok.
    destruct (ih (proj2 ok bound) final' after agrees live') as (w' & cfg & paired & steps & more).
    exists w',cfg. split; [assumption|]. split; [eapply rt_trans; eassumption|assumption].
Qed.

(* The last reached pair of stores is observable even if the next
   instruction traps or there is no fuel left to evaluate it. *)
Definition conclusion f n initial out left :=
  exists k g saved t u cfg, prefix all f [] s k g saved t /\
    coupled t u /\ live u g saved cfg /\ reduces initial cfg /\
    ((n = k /\ out = Err (Exhausted,t) /\ left = 0) \/
     (n = S k + left /\ step_once all g saved t = Done out /\
       ((length saved = 1023 /\ out = Err (Exhausted,t)) \/
        (exists result, out = FrameExecution.returned t result /\
          (match result with Some vs => map typeof vs = outputs | None => True end) /\
          reduces cfg (tt,u,root,FunctionExecution.result_code result))))).

Theorem execution f n initial first out left :
  closed -> initial_stores -> live w f [] first -> reduces initial first ->
  evaluate n all f [] s = (out,left) -> conclusion f n initial out left.
Proof.
  intros ready good active entered eval.
  destruct (accounting _ _ _ _ _ _ _ eval) as
    [[-> (g & saved & final & run & ->)]|(k & g & saved & final & used & run & stop)].
  - destruct (preserve_prefix _ _ _ _ _ _ _ ready run (Nat.le_0_l _) w _ (begin good) active)
      as (u & after & same & steps & next).
    exists n,g,saved,final,u,after. do 3 (split; [assumption|]).
    split; [eapply rt_trans; eassumption|]. left. auto.
  - destruct (preserve_prefix _ _ _ _ _ _ _ ready run (Nat.le_0_l _) w _ (begin good) active)
      as (u & after & same & steps & next).
    exists k,g,saved,final,u,after. do 3 (split; [assumption|]).
    split; [eapply rt_trans; eassumption|]. right. split; [assumption|]. split; [assumption|].
    pose proof (proj1 (prefix_bound _ _ _ _ _ _ _ _ run (Nat.le_0_l _))) as limit.
    destruct (step final u same _ _ _ ready limit next) as
      [last prev t' u' ended more _ _ _|result done reduced typed|depth exhausted]; [congruence| |].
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
  closed -> initial_stores -> nth_error all (fst addr) = Some m ->
  defined addr a (Tf (map typeof args) outputs) ->
  agreement m addr a args budget.
Proof.
  intros ready good loaded provided.
  destruct (ready _ _ _ provided) as
    (guest & id & groups & tree & body & owner & C & here & entry & corr & small &
     legal & allowed & found & linked).
  rewrite loaded in here. injection here as <-.
  destruct (start_call _ _ _ _ _ _ _ _ _ owner loaded entry corr) as [_ [started entered]].
  assert (member : participates m).
  { exists addr,a,(Tf (map typeof args) outputs). now split. }
  pose proof (enter_active w _ _ _ _ _ _ _ _ _ _ root member loaded entry corr small legal allowed linked) as local.
  destruct budget as [limit spent]. unfold agreement. cbn [fst snd].
  set (n := allowance m addr (limit,spent)).
  set (f := start addr (map word args) (result_tags outputs)).
  destruct (evaluate n all f [] s) as [out left] eqn:eval.
  exists out,left. split.
  - destruct (accounting _ _ _ _ _ _ _ eval) as [[-> _]|(k & g & saved & final & used & _)]; lia.
  - split.
    + rewrite (proj1 (started s (limit,spent))). now apply charge_result.
    + eapply execution; [exact ready|exact good| |exact (entered w a root found)|exact eval].
      exists root,outputs. eexists. exists (fun cfg => cfg).
      split; [constructor|]. split; [exact local|reflexivity].
Qed.

Theorem final_state m addr a args budget out billed :
  agreement m addr a args budget ->
  run all addr (map word args) s budget = (out,billed) ->
  exists after, coupled (StoreEffects.final_store out) after.
Proof.
  intros (result & left & _ & actual & k & g & saved & t & u & cfg & _ & same & _ & _ & stop) run.
  rewrite run in actual. injection actual as -> _. exists u.
  destruct stop as [(_ & -> & _)|(_ & _ & [(_ & ->)|(values & -> & _)])]; try exact same.
  destruct values; exact same.
Qed.
End Installed.

Print Assumptions step.
Print Assumptions invoke.
