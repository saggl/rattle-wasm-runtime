(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem typing interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ControlExecution
  HostExecution MeteredCalls EntryExecution StructuredExecution CallExecution.
From Proof Require CombinedStore MixedExecution HostHistory Reference StateAccess StateExecution
  StoreEffects MemoryExecution FunctionExecution CallDispatch CapabilitySafety IntegerSteps LinkedPrograms.
Import ListNotations interpreter_func.EmptyHost.
Module B := CombinedStore.
Module M := MixedExecution.
Module C := CapabilitySafety.
Local Notation word := GlobalValues.word.
Local Notation words := ControlTargets.words.
Local Notation surround := MemoryExecution.surround.
Local Notation tags := TypingBridge.Indexed.tags_of.
Local Notation config := (unit * store_record * datatypes.frame * list administrative_instruction)%type.
Local Notation layout := MemoryExecution.layout.
Local Notation host_type := HostExecution.signature.
Local Opaque Nat.pow Nat.div Nat.modulo.

Section Program.
Variables (all : list instance) (s : store) (w : store_record) (p : program).
Local Notation image := (B.attach all).
Local Notation path := (B.path true).
Local Notation at_channel := (B.project all).
Local Notation slot := (M.host_address all).
Local Notation invoke u caller a args :=
  (tt,u,caller,seq.cat (v_to_e_list args) [AI_invoke a]).

(* Native closures come from the guest store. A host slot must be the
   actual capability exported by the defining instance, at its own index. *)
Definition external addr a tf :=
  exists m h id,
    nth_error all (fst addr) = Some m /\
    nth_error (funcs m) (snd addr) = Some (id,tags tf) /\
    M.handles m = [h] /\ tf = host_type h /\ a = B.offset w (slot (fst addr)).

Definition linked := forall addr a tf, p addr a tf ->
  installed all s w p true true addr a tf \/ external addr a tf.

Lemma registered_at addr a tf :
  linked -> p addr a tf ->
  signature all addr = Some (tags tf) /\
  exists cl, nth_error (s_funcs (image w)) a = Some cl /\ cl_type cl = tf.
Proof.
  intros ready entry. destruct (ready _ _ _ entry) as [guest|(m & h & id & here & decl & binding & -> & ->)].
  - destruct (registered _ _ _ _ _ _ _ _ _ guest) as [sig (cl & hit & type)].
    split; [assumption|]. exists (B.native cl). split; [now apply B.guest|].
    destruct cl as [|? []]. exact type.
  - split; [unfold signature; now rewrite here,decl|]. exists (M.closure h).
    split; [apply B.installed|reflexivity].
    rewrite <- (app_nil_r all) at 1. exact (M.installed _ _ _ _ here binding []).
Qed.

Definition dispatch u ref selector j es :=
  forall c, reduce (host_instance:=byte_host) c (image u) ref
    (to_e_list (CallDispatch.call_instruction selector j)) c (image u) ref es.

Lemma select u m ctx index ref selector j tf :
  linked -> layout u = layout w -> bindings_match s w p true m ctx index (f_inst ref) ->
  call_type ctx selector j = Some tf ->
  match pick all m index selector j s with
  | None => dispatch u ref selector j [AI_trap]
  | Some addr => exists a, p addr a tf /\ dispatch u ref selector j [AI_invoke a]
  end.
Proof.
  intros ready stable [_ [direct [types_ok [sigs slots]]]] typed.
  assert (s_funcs (image u) = s_funcs (image w)) as functions.
  { cbn [B.attach s_funcs]. now rewrite (f_equal MemoryExecution.functions_of stable :
      s_funcs u = s_funcs w). }
  destruct selector as [c|].
  - assert (tag : nth_error (types m) j = Some (tags tf))
      by (rewrite sigs,nth_error_map; unfold call_type in typed; now rewrite typed).
    assert (reference : nth_error (inst_types (f_inst ref)) j = Some tf)
      by (rewrite types_ok; exact typed).
    rewrite (lookup_entry all s m index j c tf tag). specialize (slots c).
    cbn zeta in slots. rewrite <- stable,CallDispatch.element_lookup in slots.
    destruct (table_entry s m (Wasm_int.nat_of_uint i32m c)) as [addr|].
    + destruct slots as (a & actual & hit & bound).
      destruct (registered_at _ _ _ ready bound) as [sig (cl & found & same)].
      rewrite <- functions in found. rewrite (checked_type _ _ _ _ sig).
      destruct (@ssrbool.idP (eqtype.eq_op tf actual)) as [equal|different].
      * apply (ssrbool.elimT eqtype.eqP) in equal. rewrite <- equal in bound.
        exists a. split; [exact bound|]. intros channel.
        eapply r_call_indirect_success; [exact hit|exact found|]. unfold stypes. now rewrite same,<- equal.
      * intros channel. eapply r_call_indirect_failure1; [exact hit|exact found|].
        unfold stypes. rewrite reference,same. intros [= eq]. apply different. apply (ssrbool.introT eqtype.eqP). exact eq.
    + intros channel. apply r_call_indirect_failure2. exact slots.
  - destruct (direct j tf typed) as (a & hit & bound).
    exists a. split; [exact bound|]. intros channel. now apply r_call.
Qed.

Lemma dispatch_path c u caller ref n ls below rest args selector j a :
  dispatch u ref selector j [AI_invoke a] ->
  path (at_channel c (body_at u caller ref n ls
    (surround below (FunctionExecution.call_code args selector j) rest)))
    (at_channel c (FunctionExecution.suspended caller n ls below rest (invoke u ref a args))).
Proof.
  intros call. unfold body_at. rewrite <- MemoryExecution.surround_code.
  change (path (at_channel c (FunctionExecution.suspended caller n ls below rest
    (tt,u,ref,to_e_list (FunctionExecution.call_code args selector j))))
    (at_channel c (FunctionExecution.suspended caller n ls below rest (invoke u ref a args)))).
  rewrite !B.suspend_project. apply B.lift,rt_step. left.
  cbn [B.project reduce_tuple]. unfold FunctionExecution.call_code. rewrite <- MemoryExecution.surround_code.
  eapply r_label with (lh:=LH_base args []); [exact (call c)|reflexivity|reflexivity].
Qed.

Lemma rejected c u caller ref n ls below rest args selector j :
  dispatch u ref selector j [AI_trap] ->
  path (at_channel c (body_at u caller ref n ls
    (surround below (FunctionExecution.call_code args selector j) rest)))
    (at_channel c (tt,u,caller,[AI_trap])).
Proof.
  intros trap. unfold FunctionExecution.call_code,MemoryExecution.surround.
  rewrite app_nil_r,<- app_assoc,app_assoc,<- map_app.
  eapply rt_trans with (y:=at_channel c
    (FunctionExecution.suspended caller n ls (below ++ args) rest (tt,u,ref,[AI_trap]))).
  - fold (surround (below ++ args) (CallDispatch.call_instruction selector j) rest).
    unfold body_at. rewrite <- MemoryExecution.surround_code.
    apply rt_step. left. exact (B.lift_step caller n ls (below ++ args) rest
      (c,image u,ref,to_e_list (CallDispatch.call_instruction selector j))
      (c,image u,ref,[AI_trap]) (trap c)).
  - apply B.ordinary,B.steps,unwind.
Qed.

(* Pending host calls are genuine AI_invoke instructions. The channel
   can change during that step, including inside nested guest frames. *)
Inductive current u caller : result_type -> activation -> config -> Prop :=
| running_guest rs f cfg :
    active all s w p true true u caller rs f cfg -> current u caller rs f cfg
| waiting addr a h i m rs :
    nth_error all (fst addr) = Some m -> M.handles m = [h] ->
    host_type h = Tf [T_i32] rs -> a = B.offset w (slot (fst addr)) ->
    current u caller rs (start addr [index i] (result_tags rs))
      (invoke u caller a [VAL_int32 i]).

Lemma enter_target c u caller addr a args rs :
  linked -> layout u = layout w -> p addr a (Tf (map typeof args) rs) ->
  exists m id cfg,
    nth_error all (fst addr) = Some m /\
    nth_error (funcs m) (snd addr) = Some (id,tags (Tf (map typeof args) rs)) /\
    current u caller rs (start addr (map word args) (result_tags rs)) cfg /\
    path (at_channel c (invoke u caller a args)) (at_channel c cfg).
Proof.
  intros ready stable placed. destruct (ready _ _ _ placed) as [guest|foreign].
  - destruct guest as (m & id & groups & tree & body & owner & ctx & here & entry & corr & small &
      legal & allowed & found & bound).
    assert (participates all p m) as member by (exists addr,a,(Tf (map typeof args) rs); now split).
    assert (s_funcs u = s_funcs w) as same by exact (f_equal MemoryExecution.functions_of stable).
    rewrite <- same in found.
    exists m,id,(Instantiation.active_body u caller
      (FunctionExecution.callee_frame owner args (TypingBridge.Indexed.flatten_groups groups))
      (length rs) body).
    split; [exact here|]. split; [exact (proj1 entry)|]. split.
    + apply running_guest. eapply enter_active; eassumption.
    + apply B.ordinary,B.steps. now apply Instantiation.enter_function.
  - destruct foreign as (m & h & id & here & decl & binding & type & address).
    exists m,id,(invoke u caller a args). split; [assumption|]. split; [assumption|].
    split; [|apply rt_refl].
    assert (map typeof args = [T_i32]) as one by (destruct h; now injection type).
    destruct args as [|v [|v' vs]]; try discriminate. destruct v; try discriminate.
    eapply waiting; [exact here|exact binding|symmetry; exact type|assumption].
Qed.

Variables (plan : C.sources) (quota : nat) (root : datatypes.frame) (outputs : result_type).
Local Notation saved := (callers all s w p true true root outputs).

Definition live u f prev cfg :=
  exists caller rs current_cfg plug, saved prev caller rs plug /\
    current u caller rs f current_cfg /\ cfg = plug current_cfg.

Lemma lift prev caller rs plug c d x y :
  saved prev caller rs plug -> path (at_channel c x) (at_channel d y) ->
  path (at_channel c (plug x)) (at_channel d (plug y)).
Proof.
  intros suspended. revert x y. induction suspended; intros x y steps; [exact steps|].
  apply IHsuspended. rewrite !B.suspend_project. now apply B.lift.
Qed.

Section Current.
Variables (t : store) (u : store_record).
Hypotheses (stable : layout u = layout w) (same : StateAccess.agrees t u).

Inductive advance (f : activation) prev before : Prop :=
| more g stack state final next :
    step_once all f prev t = More g stack state ->
    StateAccess.agrees state final -> layout final = layout w ->
    path (at_channel (output t) before) (at_channel (output state) next) ->
    live final g stack next -> advance f prev before
| finish result state :
    step_once all f prev t = Done (FrameExecution.returned state result) ->
    StateAccess.agrees state u ->
    path (at_channel (output t) before)
      (at_channel (output state) (tt,u,root,FunctionExecution.result_code result)) ->
    (match result with Some vs => map typeof vs = outputs | None => True end) ->
    advance f prev before
| limit :
    step_once all f prev t = Done (Err (Exhausted,t)) ->
    (length prev = 1023 \/ exists cap data, output t = Some (cap,data) /\ length data = cap) ->
    advance f prev before.

Lemma settle f prev before caller rs plug result state :
  saved prev caller rs plug ->
  step_once all f prev t = complete result prev state -> StateAccess.agrees state u ->
  path (at_channel (output t) before)
    (at_channel (output state) (plug (tt,u,caller,FunctionExecution.result_code result))) ->
  (match result with Some vs => map typeof vs = rs | None => True end) ->
  advance f prev before.
Proof.
  intros suspended move paired reduced typed. destruct result as [vs|].
  - destruct suspended as [|saved_frame prev ref results caller rs plug ls below rest resume next].
    + apply (finish _ _ _ (Some vs) state); assumption.
    + eapply more; [exact move|exact paired|exact stable|exact reduced|].
      exists caller,rs. eexists. exists plug. split; [exact resume|]. split.
      * apply running_guest. exact (next u vs typed).
      * cbn [FunctionExecution.result_code]. now rewrite restore.
  - apply (finish _ _ _ None state); [exact move|assumption| |exact I].
    eapply rt_trans; [exact reduced|]. apply B.execution. eapply propagate; eassumption.
Qed.

Lemma host_step prev caller rs plug addr a h i m :
  C.confined plan quota all t ->
  saved prev caller rs plug ->
  nth_error all (fst addr) = Some m -> M.handles m = [h] ->
  host_type h = Tf [T_i32] rs -> a = B.offset w (slot (fst addr)) ->
  advance (start addr [index i] (result_tags rs)) prev
    (plug (invoke u caller a [VAL_int32 i])).
Proof.
  intros safe suspended here binding type ->.
  assert (s_funcs u = s_funcs w) as funcs by exact (f_equal MemoryExecution.functions_of stable).
  assert (nth_error (s_funcs (image u)) (B.offset w (slot (fst addr))) = Some (M.closure h)) as found.
  { unfold B.offset. rewrite <- funcs. apply B.installed.
    rewrite <- (app_nil_r all) at 1. exact (M.installed _ _ _ _ here binding []). }
  pose proof (C.granted _ _ _ _ safe _ _ here) as grant.
  unfold C.permitted in grant. unfold M.handles in binding.
  set (f := start addr [index i] (result_tags rs)).
  assert (step_once all f prev t = MeteredCalls.host prev (request t h i)) as move.
  { unfold step_once. change (address f) with addr. rewrite here.
    destruct (code m); try discriminate; injection binding as <-; reflexivity. }
  destruct (code m) as [|data|]; try discriminate; injection binding as <-.
  - destruct grant as [_ [good _]]. injection type as <-.
    destruct (nth_error data (index i)) as [n|] eqn:hit.
    + assert (n < 2 ^ 32) as small.
      { unfold C.octets in good. rewrite Forall_forall in good. specialize (good n (nth_error_In _ _ hit)).
        change (n < 2 ^ 8) in good. eapply Nat.lt_le_trans; [exact good|apply Nat.pow_le_mono_r; lia]. }
      eapply settle with (result:=Some [byte_value n]) (state:=t); [exact suspended| |exact same| |reflexivity].
      * cbn [request] in move. rewrite (read_hit _ _ _ _ hit) in move.
        rewrite (IntegerSteps.A32.no_wrap _ small) in move. exact move.
      * eapply lift; [exact suspended|]. apply rt_step. left.
        apply (invoke_host t (image u) caller _ (Some data) i (output t) (result_values [byte_value n]));
          [exact good|exact found|].
        cbn [request]. now rewrite (read_hit _ _ _ _ hit).
    + apply nth_error_None in hit. eapply settle with (result:=None) (state:=t);
        [exact suspended| |exact same| |exact I].
      * cbn [request] in move. rewrite (read_miss _ _ _ hit) in move. exact move.
      * eapply lift; [exact suspended|]. apply rt_step. left.
        apply (invoke_host t (image u) caller _ (Some data) i (output t) result_trap); [exact good|exact found|].
        cbn [request]. now rewrite (read_miss _ _ _ hit).
  - destruct grant as (cap & data & _ & channel). injection type as <-.
    pose proof (C.capacity _ _ _ _ safe _ _ channel) as bound.
    cbn [request] in move. unfold write,cond,ltb in move. rewrite channel in move.
    destruct (Nat.ltb 255 (index i)) eqn:invalid.
    + eapply settle with (result:=None) (state:=t); [exact suspended|exact move|exact same| |exact I].
      eapply lift; [exact suspended|]. apply rt_step. left.
      apply (invoke_host t (image u) caller _ None i (output t) result_trap); [exact I|exact found|].
      unfold request,write,cond,ltb. rewrite channel,invalid. cbn [response]. now rewrite channel.
    + destruct (Nat.ltb (length data) cap) eqn:space.
      * set (state := shared (memories t) (pages_left t) (globals t) (entries t)
          (Some (cap,data ++ [index i]))).
        eapply settle with (result:=Some []) (state:=state);
          [exact suspended|exact move|exact same| |reflexivity].
        eapply lift; [exact suspended|]. apply rt_step. left.
        apply (invoke_host t (image u) caller _ None i (output state) (result_values [])); [exact I|exact found|].
        unfold request,write,cond,ltb. now rewrite channel,invalid,space.
      * apply limit; [exact move|]. right. exists cap,data. split; [assumption|now apply Nat.ltb_ge in space; lia].
Qed.

Theorem step f prev before :
  linked -> protected all s t -> C.confined plan quota all t ->
  length prev <= 1023 -> live u f prev before -> advance f prev before.
Proof.
  intros ready [safe _] good depth (caller & rs & cfg & plug & suspended & active & ->).
  destruct active as [rs f cfg guest|addr a h i m rs here binding type found].
  2: { eapply host_step; eassumption. }
  destruct guest as (m & body & ctx & member & declared & state).
  destruct (one_step _ _ _ _ _ _ _ _ _ _ _ declared state) as
    [g after move reduced next|result stop reduced typed|
     ref ls below rest selector j args results tail enabled bound signature -> call resume|
     ref ls vs rest op bs i ts enabled bound -> fetched ins permit typed stack resume].
  - eapply more; [exact (move prev t)|exact same|exact stable| |].
    + eapply lift; [exact suspended|]. exact (B.execution all true (output t) _ _ reduced).
    + exists caller,rs,after,plug. split; [assumption|]. split; [|reflexivity].
      apply running_guest. exists m,body,ctx. auto.
  - eapply settle; [exact suspended|apply stop|exact same| |assumption].
    eapply lift; [exact suspended|]. exact (B.execution all true (output t) _ _ reduced).
  - specialize (call prev t).
    assert (chosen : pick all m (fst (address f)) selector j t =
                     pick all m (fst (address f)) selector j s).
    { unfold pick. now rewrite (StoreEffects.tables_fixed _ _ safe). }
    rewrite chosen in call.
    pose proof (select _ _ _ _ _ _ _ _ ready stable bound signature) as selected.
    destruct (pick all m (fst (address f)) selector j s) as [addr|] eqn:chosen_addr.
    + destruct selected as (a & provided & dispatch_ok).
      destruct (enter_target (output t) u ref _ _ _ _ ready stable provided) as
        (target & id & cfg & here & decl & entered & reduction).
      rewrite (enter_call all addr target id _ _ (continued f (words args ++ tail) (locals f))
        (map word args) tail prev t
        here decl ltac:(cbn [TypingBridge.Indexed.tags_of]; now rewrite !map_length) eq_refl) in call.
      destruct (Nat.ltb (length prev) 1023) eqn:ok.
      * eapply more with (next:=plug (FunctionExecution.suspended caller (length rs) ls below rest cfg));
          [exact call|exact same|exact stable| |].
        -- eapply lift; [exact suspended|]. eapply rt_trans.
           ++ exact (dispatch_path _ _ _ _ _ _ _ _ args _ _ _ dispatch_ok).
           ++ rewrite !B.suspend_project. now apply B.lift.
        -- exists ref,results,cfg,(fun x => plug (FunctionExecution.suspended caller (length rs) ls below rest x)).
           split; [|now split]. apply push; [exact suspended|].
           intros final vs types. exists m,body,ctx. split; [exact member|]. split; [exact declared|].
           exact (change_store _ _ _ _ _ _ _ _ _ _ _ (resume vs types) final).
      * apply limit; [exact call|left; apply Nat.ltb_ge in ok; lia].
    + eapply settle with (result:=None) (state:=t); [exact suspended|exact call|exact same| |exact I].
      eapply lift; [exact suspended|]. now apply rejected.
  - assert (ready_here : StateExecution.ready t u m ref (context_at ctx rs ls)).
    { unfold StateExecution.ready. rewrite (StoreEffects.ceilings _ _ safe),stable. exact (proj1 bound eq_refl). }
    destruct (Reference.access true _ _ _ _ _ _ _ _ _ _ _ _ _ same
      (StoreEffects.sound _ _ safe) ready_here fetched ins permit typed stack) as
      [(state' & final & us & updated & fixed & channel & types & move & reduced)|(trap & reduced)].
    + eapply more; [exact (move prev)|exact updated|exact (eq_trans fixed stable)| |].
      * rewrite channel. eapply lift; [exact suspended|]. apply B.execution. apply (reduced caller (length rs) ls rest).
      * exists caller,rs. eexists. exists plug. split; [exact suspended|]. split; [|reflexivity].
        apply running_guest. exists m,body,ctx. split; [exact member|]. split; [assumption|].
        exact (change_store _ _ _ _ _ _ _ _ _ _ _ (resume us types) final).
    + eapply settle with (result:=None) (state:=t); [exact suspended|exact (trap prev)|exact same| |exact I].
      eapply lift; [exact suspended|]. exact (B.execution all true (output t) _ _ (reduced caller (length rs) ls rest)).
Qed.
End Current.

(* One charge pairs a guest or authorized host transition with the
   corresponding path in the combined store, including the suspended
   callers. The last live state is still present when fuel runs out. *)
Inductive charged : activation -> list activation -> store -> config ->
    nat -> activation -> list activation -> store -> config -> Prop :=
| pause f prev t before : charged f prev t before 0 f prev t before
| charge f prev t before u g stack state next n last saved final after :
    layout u = layout w -> StateAccess.agrees t u -> live u f prev before ->
    M.step plan all f prev t (More g stack state) ->
    path (at_channel (output t) before) (at_channel (output state) next) ->
    charged g stack state next n last saved final after ->
    charged f prev t before (S n) last saved final after.

Lemma resume f prev t before n g stack final after :
  charged f prev t before n g stack final after -> C.confined plan quota all t ->
  prefix all f prev t n g stack final /\ C.confined plan quota all final.
Proof.
  induction 1 as [|f prev t before u g stack state next n last saved final after
    fixed paired active step reduced rest ih]; intros safe; [split; [constructor|assumption]|].
  pose proof (M.replay_step _ _ _ _ _ _ _ safe step) as move.
  destruct (ih (M.advance _ _ _ _ _ _ _ _ _ safe move)) as [steps permit].
  split; [econstructor; eassumption|assumption].
Qed.

Lemma reductions f prev t before n g stack final after :
  charged f prev t before n g stack final after ->
  path (at_channel (output t) before) (at_channel (output final) after).
Proof.
  induction 1; [apply rt_refl|eapply rt_trans; eassumption].
Qed.

Lemma prefix_path n f prev t g stack final :
  linked -> prefix all f prev t n g stack final -> length prev <= 1023 ->
  forall u before, protected all s t -> C.confined plan quota all t ->
    layout u = layout w -> StateAccess.agrees t u -> live u f prev before ->
  exists last after,
    protected all s final /\ C.confined plan quota all final /\
    layout last = layout w /\ StateAccess.agrees final last /\ live last g stack after /\
    charged f prev t before n g stack final after.
Proof.
  intros ready run. induction run as
    [f prev state|f prev state g callers t n last stack final move run ih];
    intros bound u before safe good fixed same active.
  - exists u,before. do 5 (split; [assumption|]). constructor.
  - destruct (step _ _ fixed same _ _ _ ready safe good bound active) as
      [other stack' next final' after actual agrees stable reduced live'|result state' stop _ _ _|stop _];
      try congruence.
    rewrite actual in move. injection move as -> -> ->.
    pose proof (step_safe all f prev state) as ok. rewrite actual in ok.
    destruct (ih (proj2 (proj1 ok) bound) final' after (proj2 ok s safe)
      (M.advance _ _ _ _ _ _ _ _ _ good actual) stable agrees live')
      as (u' & cfg & sound & permission & layout' & view & active' & more).
    exists u',cfg. do 5 (split; [assumption|]).
    pose proof (M.next_step _ _ _ f prev state good) as move. rewrite actual in move.
    eapply charge; [exact fixed|exact same|exact active|exact move|exact reduced|exact more].
Qed.

(* For any finite allowance, compare the actual invocation in a store
   containing both kinds of closure. Resource cuts end at the last live
   frame. A return or trap reaches the final store and output channel. *)
Definition observed m addr a args budget reply u :=
  let n := allowance m addr budget in
  let f := start addr (map word args) (result_tags outputs) in
  let initial := at_channel (output s) (invoke w root a args) in
  exists k g stack t cfg first, charged f [] s first k g stack t cfg /\
    layout u = layout w /\ StateAccess.agrees t u /\ live u g stack cfg /\
    path initial (at_channel (output s) first) /\
    ((k = n /\ reply = (Err (Exhausted,t),billed (fst budget) (snd budget) n)) \/
     (k < n /\ snd reply = billed (fst budget) (snd budget) (S k) /\
      M.step plan all g stack t (Done (fst reply)) /\
      ((fst reply = Err (Exhausted,t) /\
         (length stack = 1023 \/ exists cap data, output t = Some (cap,data) /\ length data = cap)) \/
       (exists result state, fst reply = FrameExecution.returned state result /\
         StateAccess.agrees state u /\
         (match result with Some vs => map typeof vs = outputs | None => True end) /\
         path (at_channel (output t) cfg)
           (at_channel (output state) (tt,u,root,FunctionExecution.result_code result)))))).

Lemma linked_entry m addr a args budget :
  linked -> nth_error all (fst addr) = Some m -> p addr a (Tf (map typeof args) outputs) ->
  run all addr (map word args) s budget =
    expected all m addr (map word args) (result_tags outputs) s budget.
Proof.
  intros ready loaded provided.
  pose proof (proj1 (registered_at _ _ _ ready provided)) as sig.
  unfold signature in sig. rewrite loaded in sig.
  destruct (nth_error (funcs m) (snd addr)) as [[id ty]|] eqn:decl; [|discriminate].
  injection sig as ->.
  assert (exists size, code_size (code m) (snd addr) = Some size) as sized.
  { destruct (ready _ _ _ provided) as [guest|(owner & h & j & hit & _ & handles & _)].
    - destruct guest as (owner & j & groups & tree & body & inst & ctx & hit & [_ [_ (bodies & wasm & entry)]] & _).
      rewrite loaded in hit. injection hit as <-. rewrite wasm. cbn [code_size]. rewrite lookup,entry. eauto.
    - rewrite loaded in hit. injection hit as <-. unfold M.handles in handles.
      destruct (code m); [discriminate|now exists 0|now exists 0]. }
  destruct sized as [size body].
  exact (entry _ _ _ _ _ _ _ _ _ _ loaded decl body (proj1 (argument_words args))).
Qed.

(* Any observed path carries its metered prefix. Resume that prefix with
   exactly the remaining fuel to recover the outcome and the final bill. *)
Theorem replay m addr a args budget reply u :
  linked -> C.confined plan quota all s ->
  nth_error all (fst addr) = Some m -> p addr a (Tf (map typeof args) outputs) ->
  observed m addr a args budget reply u ->
  run all addr (map word args) s budget = reply.
Proof.
  intros ready safe loaded provided (k & g & stack & t & cfg & first & charges & _ & _ & _ & _ & ended).
  destruct (resume _ _ _ _ _ _ _ _ _ charges safe) as [steps permit].
  rewrite (linked_entry m addr a args budget ready loaded provided).
  destruct budget as [limit spent]. unfold expected.
  set (n := allowance m addr (limit,spent)) in *.
  destruct ended as [(-> & ->)|(short & billed_steps & done & _)].
  - pose proof (resume_prefix _ _ _ _ _ _ _ _ steps 0) as cut.
    rewrite Nat.add_0_r in cut. rewrite cut. cbn [evaluate fst snd].
    now rewrite Nat.sub_0_r,bill.
  - apply (M.replay_step _ _ _ _ _ _ _ permit) in done.
    set (left := n - S k).
    pose proof (resume_prefix _ _ _ _ _ _ _ _ steps (S left)) as finish.
    replace (k + S left) with n in finish by (unfold left; lia).
    rewrite finish. cbn [evaluate]. rewrite done. cbn [fst snd] in *.
    rewrite bill. replace (n-left) with (S k) by (unfold left; lia).
    rewrite <- billed_steps. now destruct reply.
Qed.

Theorem execution m addr a args budget :
  linked -> C.confined plan quota all s -> StateAccess.agrees s w ->
  nth_error all (fst addr) = Some m -> p addr a (Tf (map typeof args) outputs) ->
  exists u, observed m addr a args budget (run all addr (map word args) s budget) u.
Proof.
  intros ready safe same loaded provided.
  destruct (enter_target (output s) w root _ _ _ _ ready eq_refl provided)
    as (target & id & cfg & here & decl & entered & reduction).
  rewrite loaded in here. injection here as <-.
  rewrite (linked_entry m addr a args budget ready loaded provided).
  unfold observed. set (n := allowance m addr budget).
  set (f := start addr (map word args) (result_tags outputs)).
  assert (live w f [] cfg) as begun.
  { exists root,outputs,cfg,(fun x => x). split; [constructor|now split]. }
  assert (protected all s s) as good.
  { split; [|auto]. apply StoreEffects.initial; [exact (C.images _ _ _ _ safe)|exact (C.capacity _ _ _ _ safe)]. }
  destruct (charge_entry all m addr (map word args) (result_tags outputs) s budget)
    as (k & g & stack & t & run & bound & ended).
  destruct (prefix_path _ _ _ _ _ _ _ ready run (Nat.le_0_l _) w cfg good safe eq_refl same begun)
    as (u & last & sound & permit & fixed & view & active & steps).
  exists u,k,g,stack,t,last,cfg. do 5 (split; [assumption|]).
  destruct ended as [cut|(short & done & bill)]; [now left|right].
  do 2 (split; [assumption|]). split.
  { rewrite <- done. now apply (M.next_step _ _ quota). }
  destruct (step _ _ fixed view _ _ _ ready sound permit bound active)
    as [next prev state final after more _ _ _ _|result state stop paired reduced typed|stop exhausted].
  - congruence.
  - right. exists result,state. injection (eq_trans (eq_sym done) stop) as eq.
    split; [exact eq|]. exact (conj paired (conj typed reduced)).
  - left. injection (eq_trans (eq_sym done) stop) as eq. split; [exact eq|exact exhausted].
Qed.

(* Erase the charges and compose the entry, live frames and terminal
   transition into a path starting at the actual WasmCert invocation. *)
Theorem path_of m addr a args budget reply u :
  observed m addr a args budget reply u ->
  let initial := at_channel (output s) (invoke w root a args) in
  (exists f prev t cfg, fst reply = Err (Exhausted,t) /\ live u f prev cfg /\
    path initial (at_channel (output t) cfg)) \/
  (exists result state, fst reply = FrameExecution.returned state result /\
    (match result with Some vs => map typeof vs = outputs | None => True end) /\
    path initial (at_channel (output state) (tt,u,root,FunctionExecution.result_code result))).
Proof.
  intros (k & g & stack & t & cfg & first & charges & _ & _ & active & enter & ended) initial.
  assert (path initial (at_channel (output t) cfg)) as reached
    by (eapply rt_trans; [exact enter|exact (reductions _ _ _ _ _ _ _ _ _ charges)]).
  destruct ended as [(_ & ->)|(_ & _ & _ & [(cut & _)|(result & state & done & _ & typed & last)])].
  - left. now exists g,stack,t,cfg.
  - left. now exists g,stack,t,cfg.
  - right. exists result,state. split; [exact done|]. split; [exact typed|].
    eapply rt_trans; eassumption.
Qed.

Lemma final_view m addr a args budget reply u :
  observed m addr a args budget reply u ->
  layout u = layout w /\ StateAccess.agrees (StoreEffects.final_store (fst reply)) u.
Proof.
  intros (k & g & stack & t & cfg & first & _ & fixed & view & _ & _ & done).
  split; [assumption|]. destruct done as [(_ & ->)|(_ & _ & _ & [(-> & _)|(result & state & -> & paired & _)])];
    try exact view. now destruct result.
Qed.
End Program.

Definition ready all s w p := linked all s w p /\ StateAccess.agrees s w.

Lemma guests providers bases w env s history all p objects :
  LinkedPrograms.world providers bases w env s history all p objects -> ready all s w p.
Proof.
  intros world. destruct (LinkedPrograms.ready _ _ _ _ _ _ _ _ _ world) as [closed initial].
  split; [intros addr a tf hit; left; now apply closed|exact (proj1 (initial eq_refl))].
Qed.

(* Growth and writes can change the data and the channel. The next call
   still uses the very same function addresses, including host addresses. *)
Lemma retained all s w p t u :
  linked all s w p -> StoreEffects.protects s t -> layout u = layout w ->
  linked all t u p.
Proof.
  intros before safe same addr a [ps rs] provided.
  assert (s_funcs u = s_funcs w) as funcs by exact (f_equal MemoryExecution.functions_of same).
  destruct (before _ _ _ provided) as [guest|host].
  - left. destruct guest as (m & id & groups & tree & body & owner & ctx &
      here & entry & corr & small & typed & allowed & found & links).
    exists m,id,groups,tree,body,owner,ctx. do 6 (split; [assumption|]). split.
    + now rewrite funcs.
    + unfold bindings_match,table_entry.
      rewrite same,(StoreEffects.tables_fixed _ _ safe),(StoreEffects.ceilings _ _ safe). exact links.
  - right. unfold external,B.offset. now rewrite funcs.
Qed.

Definition simulated plan pages limit :=
  forall all s budget, C.stage plan pages limit (all,s,budget) ->
  forall w p, ready all s w p ->
  forall root results addr a args, p addr a (Tf (map typeof args) results) ->
    let reply := run all addr (map word args) s budget in
    let final := StoreEffects.final_store (fst reply) in
    exists m u, nth_error all (fst addr) = Some m /\
      observed all s w p plan root results m addr a args budget reply u /\
      ready all final u p /\ C.stage plan pages limit (all,final,snd reply).

Theorem staged plan pages limit :
  Forall C.suitable plan -> simulated plan pages limit.
Proof.
  intros good all s budget stage w p [linked_ok paired] root results addr a args provided reply final.
  pose proof (proj1 (C.stages _ _ _ _ good stage)) as safe.
  pose proof (proj1 (registered_at _ _ _ _ _ _ _ linked_ok provided)) as entry.
  unfold signature in entry. destruct (nth_error all (fst addr)) as [m|] eqn:here; [|discriminate].
  destruct (execution all s w p plan pages root results m addr a args budget
    linked_ok safe paired here provided) as [u seen].
  destruct (final_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ seen) as [fixed view].
  exists m,u. split; [reflexivity|]. split; [exact seen|]. split.
  - split; [|exact view]. eapply retained; [exact linked_ok| |exact fixed].
    exact (proj1 (proj1 (run_safety all addr (map word args) s budget
      (C.images _ _ _ _ safe) (C.capacity _ _ _ _ safe)))).
  - eapply C.returned with (out:=fst reply) (addr:=addr) (args:=map word args);
      [exact stage|now unfold reply; destruct (run _ _ _ _ _)].
Qed.
