(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem typing interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ControlExecution
  HostExecution MeteredCalls EntryExecution StructuredExecution CallExecution.
From Proof Require RuntimeCycle RuntimeInstruction MachineTrace CombinedStore MixedExecution
  HostHistory Reference StateAccess StateExecution
  StoreEffects MemoryExecution FunctionExecution CallDispatch CapabilitySafety IntegerSteps LinkedPrograms.
Import ListNotations interpreter_func.EmptyHost.
Module R := RuntimeCycle.
Module D := RuntimeInstruction.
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
Local Notation red := (reduce_tuple (host_instance:=byte_host)).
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
    M.handles m = [h] /\ tf = host_type h /\ a = B.offset w (slot (fst addr)) /\
    snd addr = 0.

Definition linked := forall addr a tf, p addr a tf ->
  installed all s w p true true addr a tf \/ external addr a tf.

Lemma registered_at addr a tf :
  linked -> p addr a tf ->
  signature all addr = Some (tags tf) /\
  exists cl, nth_error (s_funcs (image w)) a = Some cl /\ cl_type cl = tf.
Proof.
  intros ready entry. destruct (ready _ _ _ entry) as [guest|(m & h & id & here & decl & binding & -> & -> & _)].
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

Lemma dispatch_step c u caller ref n ls below rest args selector j a :
  dispatch u ref selector j [AI_invoke a] ->
  red (at_channel c (body_at u caller ref n ls
    (surround below (FunctionExecution.call_code args selector j) rest)))
    (at_channel c (FunctionExecution.suspended caller n ls below rest (invoke u ref a args))).
Proof.
  intros call. unfold body_at. rewrite <- MemoryExecution.surround_code.
  change (red (at_channel c (FunctionExecution.suspended caller n ls below rest
    (tt,u,ref,to_e_list (FunctionExecution.call_code args selector j))))
    (at_channel c (FunctionExecution.suspended caller n ls below rest (invoke u ref a args)))).
  rewrite !B.suspend_project. apply B.lift_step.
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
    snd addr = 0 -> current u caller rs (start addr [index i] (result_tags rs))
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
  - destruct foreign as (m & h & id & here & decl & binding & type & address & zero).
    exists m,id,(invoke u caller a args). split; [assumption|]. split; [assumption|].
    split; [|apply rt_refl].
    assert (map typeof args = [T_i32]) as one by (destruct h; now injection type).
    destruct args as [|v [|v' vs]]; try discriminate. destruct v; try discriminate.
    eapply waiting; [exact here|exact binding|symmetry; exact type|assumption|assumption].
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

Lemma lift_reduction prev caller rs plug c x y :
  saved prev caller rs plug -> red (at_channel c x) (at_channel c y) ->
  red (at_channel c (plug x)) (at_channel c (plug y)).
Proof.
  intros suspended. revert x y. induction suspended; intros x y step; [exact step|].
  apply IHsuspended. rewrite !B.suspend_project. now apply B.lift_step.
Qed.

(* Include one return per frame. Resuming a caller changes its operands
   but leaves its address and program counter unchanged. *)
Fixpoint weight (frames : list activation) :=
  match frames with
  | [] => 0
  | f :: stack => S (remaining all f + weight stack)
  end.

Definition moves n k x y := B.positive true x y \/ (x = y /\ k < n).

Lemma decreases n k x y : k < n -> path x y -> moves n k x y.
Proof.
  intros smaller steps. destruct (B.first _ _ _ steps); [now right|now left].
Qed.

Lemma moves_path n k x y : moves n k x y -> path x y.
Proof.
  intros [(z & step & more)|[-> _]]; [|apply rt_refl].
  eapply rt_trans; [apply rt_step; exact step|exact more].
Qed.

Section Current.
Variables (t : store) (u : store_record).
Hypotheses (stable : layout u = layout w) (same : StateAccess.agrees t u).

Inductive advance (f : activation) prev before : Prop :=
| more g stack state final next :
    step_once all f prev t = More g stack state ->
    StateAccess.agrees state final -> layout final = layout w ->
    moves (weight (f::prev)) (weight (g::stack))
      (at_channel (output t) before) (at_channel (output state) next) ->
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
    + eapply more; [exact move|exact paired|exact stable| |].
      { apply decreases; [|exact reduced]. cbn [weight].
        change (S (remaining all saved_frame + weight prev) <
          S (remaining all f + S (remaining all saved_frame + weight prev))). lia. }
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
  destruct active as [rs f cfg guest|addr a h i m rs here binding type found zero].
  2: { eapply host_step; eassumption. }
  destruct guest as (m & body & ctx & member & declared & state).
  destruct (one_step _ _ _ _ _ _ _ _ _ _ _ declared state) as
    [g after move reduced advances next|result stop reduced typed|
     ref ls below rest selector j args results tail enabled bound signature -> call resume|
     ref ls vs rest op bs i ts enabled bound -> fetched ins permit typed stack resume].
  - eapply more; [exact (move prev t)|exact same|exact stable| |].
    + destruct advances as [smaller|(x & y & prefix & jump & suffix)].
      * apply decreases; [cbn [weight]; lia|].
        eapply lift; [exact suspended|]. exact (B.execution all true (output t) _ _ reduced).
      * left. eapply B.through with (y:=at_channel (output t) (plug x))
          (z:=at_channel (output t) (plug y)).
        -- eapply lift; [exact suspended|]. exact (B.execution all true (output t) _ _ prefix).
        -- left. eapply lift_reduction; [exact suspended|].
           destruct x as [[[hs st] fr] es],y as [[[hs' st'] fr'] es'].
           exact (B.transport all (output t) _ _ _ _ _ _ _ _ jump).
        -- eapply lift; [exact suspended|]. exact (B.execution all true (output t) _ _ suffix).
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
        -- left. eexists. split.
           ++ left. eapply lift_reduction; [exact suspended|].
              exact (dispatch_step _ _ _ _ _ _ _ _ args _ _ _ dispatch_ok).
           ++ eapply lift; [exact suspended|]. rewrite !B.suspend_project. now apply B.lift.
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
      * apply decreases; [pose proof (walked _ _ _ _ (words us ++ T.saved ls) (locals f) fetched);
          cbn [weight]; lia|].
        rewrite channel. eapply lift; [exact suspended|]. apply B.execution. apply (reduced caller (length rs) ls rest).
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

(* Common terminal observations, independent of the fuel allowance. *)
Definition terminal (stack : list activation) t cfg u out :=
  (out = Err (Exhausted,t) /\
    (length stack = 1023 \/ exists cap data, output t = Some (cap,data) /\ length data = cap)) \/
  (exists result state, out = FrameExecution.returned state result /\
    StateAccess.agrees state u /\
    (match result with Some vs => map typeof vs = outputs | None => True end) /\
    path (at_channel (output t) cfg)
      (at_channel (output state) (tt,u,root,FunctionExecution.result_code result))).

(* The same live frames can be related without choosing a budget.
   Retain the intermediate stores, including the final one, in the
   order required by Machine.Derives. *)
Definition aligned f prev t cfg u :=
  protected all s t /\ C.confined plan quota all t /\ length prev <= 1023 /\
  layout u = layout w /\ StateAccess.agrees t u /\ live u f prev cfg.

Lemma prepared f prev t cfg u :
  aligned f prev t cfg u -> R.prepared all f t.
Proof.
  intros (_ & safe & _ & _ & _ & caller & rs & here & plug & _ & active & _).
  destruct active as [rs f inner guest|addr a h i m rs loaded binding type found zero].
  - destruct guest as (m & body & ctx & _ & _ & state).
    destruct (return_stack _ _ _ _ _ _ _ _ _ _ _ state) as [current small].
    eapply R.guest; eassumption.
  - pose proof (C.granted _ _ _ _ safe _ _ loaded) as grant.
    unfold M.handles in binding. unfold C.permitted in grant.
    destruct (code m) as [|bytes|] eqn:impl; try discriminate.
    + eapply R.input; [exact loaded|exact impl|exact zero|reflexivity].
    + destruct grant as (cap & data & _ & channel).
      eapply R.output_call; [exact loaded|exact impl|exact zero|reflexivity|congruence].
Qed.

Definition edge f prev t cfg g stack state next :=
  M.step plan all f prev t (More g stack state) /\
  moves (weight (f::prev)) (weight (g::stack))
    (at_channel (output t) cfg) (at_channel (output state) next).

Definition stopped f prev t cfg u out :=
  M.step plan all f prev t (Done out) /\ terminal prev t cfg u out.

Lemma progress f prev t cfg u :
  linked -> aligned f prev t cfg u ->
  match step_once all f prev t with
  | Done out => stopped f prev t cfg u out
  | More g stack state => exists next v, edge f prev t cfg g stack state next /\
      aligned g stack state next v
  end.
Proof.
  intros ready (safe & good & depth & stable & view & active).
  pose proof (M.next_step _ _ _ f prev t good) as move.
  destruct (step t u stable view _ _ _ ready safe good depth active)
    as [g stack state v next advance same fixed reduced running|
        result state finish paired reduced typed|cut resource].
  - rewrite advance in move |- *.
    pose proof (step_safe all f prev t) as ok. rewrite advance in ok.
    exists next,v. split; [now split|]. split; [exact (proj2 ok s safe)|].
    split; [exact (M.advance _ _ _ _ _ _ _ _ _ good advance)|].
    exact (conj (proj2 (proj1 ok) depth) (conj fixed (conj same running))).
  - rewrite finish in move |- *. split; [assumption|].
    right. exists result,state. auto.
  - rewrite cut in move |- *. split; [assumption|]. now left.
Qed.

Lemma instructions ops a prev t cfg u :
  linked -> aligned (EntryExecution.frame a) (stack prev) t cfg u ->
  D.ticks ops all a prev t ->
  R.instructions (D.call_instruction (D.tick ops)) all a prev t.
Proof.
  intros ready (_ & _ & _ & stable & paired & caller & rs & inner & plug & _ & active & _) ticks.
  intros m body [op bs] current found.
  remember (EntryExecution.frame a) as f in active,current.
  destruct active as [rs f inner guest|addr id h i target rs loaded binding type slot_ok zero].
  - subst f. destruct guest as (owner & fn & ctx & _ & _ & sync).
    destruct (return_stack _ _ _ _ _ _ _ _ _ _ _ sync) as [[hit (defs & impl & decl)] _].
    destruct current as [at_m (bodies & wasm & entry)].
    rewrite at_m in hit. injection hit as <-. rewrite wasm in impl. injection impl as <-.
    rewrite entry in decl. injection decl as <-.
    assert ((op = 16 \/ op = 17) \/ (32 <= op <= 36) \/ D.operand op \/
      (op <> 16 /\ op <> 17 /\ ~ (32 <= op <= 36) /\ ~ D.operand op)) as kind.
    { unfold D.operand,D.O.covered. destruct (D.O.supported op); intuition lia. }
    destruct kind as [call|[variable|[operand|[direct [indirect [vars rest]]]]]].
    + eapply D.dispatch; [|exact sync|exact found|exact call].
      intros addr id tf provided. exact (proj1 (registered_at _ _ _ ready provided)).
    + eapply D.variables; [exact stable|exact paired|exact sync|exact found|exact variable].
    + eapply D.stack_step; [exact sync|exact found|exact operand].
    + eapply ticks; [split; [exact at_m|now exists bodies]|exact found|assumption..].
  - destruct current as [at_m (bodies & wasm & entry)].
    change (nth_error all (fst addr) = Some m) in at_m.
    rewrite loaded in at_m. injection at_m as ->.
    unfold M.handles in binding. now rewrite wasm in binding.
Qed.

Theorem raw_execution ops n : linked -> forall a prev t cfg u,
  aligned (EntryExecution.frame a) (stack prev) t cfg u ->
  D.checked ops all n (a,prev,t) ->
  R.execution (D.call_instruction (D.tick ops)) n all (a,prev,t) =
    evaluate n all (EntryExecution.frame a) (stack prev) t.
Proof.
  intros ready. induction n as [|n ih]; intros a prev t cfg u here steps; [reflexivity|].
  cbn [D.checked] in steps. destruct steps as [ins rest].
  pose proof (R.one _ _ _ _ _ (prepared _ _ _ _ _ here)
    (instructions _ _ _ _ _ _ ready here ins)) as same.
  pose proof (progress _ _ _ _ _ ready here) as more.
  cbn [R.execution evaluate]. rewrite <- same in more |- *.
  destruct (R.cycle (D.call_instruction (D.tick ops)) all (a,prev,t)) as [[[g saved] state]|s' r|fault s']; try reflexivity.
  cbn [R.project] in more. destruct more as (next & v & _ & there).
  exact (ih _ _ _ _ _ there rest).
Qed.

Lemma prefix_path n f prev t g stack final :
  linked -> prefix all f prev t n g stack final ->
  forall u before, aligned f prev t before u ->
  exists last after, aligned g stack final after last /\ charged f prev t before n g stack final after.
Proof.
  intros ready run. induction run as
    [f prev state|f prev state g callers t n last stack final move run ih];
    intros u before here.
  - exists u,before. split; [assumption|constructor].
  - pose proof (progress _ _ _ _ _ ready here) as one. rewrite move in one.
    destruct one as (after & v & [transition reduced] & there).
    destruct (ih v after there) as (z & cfg & finish & more).
    exists z,cfg. split; [assumption|].
    destruct here as (_ & _ & _ & fixed & same & active).
    eapply charge; [exact fixed|exact same|exact active|exact transition|exact (moves_path _ _ _ _ reduced)|exact more].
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
      terminal stack t cfg u (fst reply))).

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

Lemma begin_call addr a args :
  linked -> C.confined plan quota all s -> StateAccess.agrees s w ->
  p addr a (Tf (map typeof args) outputs) ->
  exists cfg, aligned (start addr (map word args) (result_tags outputs)) [] s cfg w /\
    path (at_channel (output s) (invoke w root a args)) (at_channel (output s) cfg).
Proof.
  intros ready safe same provided.
  destruct (enter_target (output s) w root _ _ _ _ ready eq_refl provided)
    as (target & id & cfg & here & decl & entered & reduction).
  exists cfg. split; [|exact reduction]. split.
  - split; [|auto]. apply StoreEffects.initial; [exact (C.images _ _ _ _ safe)|exact (C.capacity _ _ _ _ safe)].
  - split; [assumption|]. split; [apply Nat.le_0_l|]. split; [reflexivity|]. split; [assumption|].
    exists root,outputs,cfg,(fun x => x). split; [constructor|now split].
Qed.

Theorem execution m addr a args budget :
  linked -> C.confined plan quota all s -> StateAccess.agrees s w ->
  nth_error all (fst addr) = Some m -> p addr a (Tf (map typeof args) outputs) ->
  exists u, observed m addr a args budget (run all addr (map word args) s budget) u.
Proof.
  intros ready safe same loaded provided.
  destruct (begin_call _ _ _ ready safe same provided)
    as (cfg & begun & reduction).
  rewrite (linked_entry m addr a args budget ready loaded provided).
  unfold observed. set (n := allowance m addr budget).
  set (f := start addr (map word args) (result_tags outputs)).
  destruct (charge_entry all m addr (map word args) (result_tags outputs) s budget)
    as (k & g & stack & t & run & bound & ended).
  destruct (prefix_path _ _ _ _ _ _ _ ready run w cfg begun) as (u & last & here & steps).
  pose proof (progress _ _ _ _ _ ready here) as one.
  destruct here as (_ & _ & _ & fixed & view & active).
  exists u,k,g,stack,t,last,cfg. do 5 (split; [assumption|]).
  destruct ended as [cut|(short & done & bill)]; [now left|right].
  do 2 (split; [assumption|]). now rewrite done in one.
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

Inductive finite : activation -> list activation -> store -> config -> store_record ->
    outcome -> list store -> Prop :=
| ended f prev t cfg u out :
    aligned f prev t cfg u -> stopped f prev t cfg u out ->
    finite f prev t cfg u out [StoreEffects.final_store out]
| followed f prev t cfg u g stack state next v out states :
    aligned f prev t cfg u -> edge f prev t cfg g stack state next ->
    finite g stack state next v out states ->
    finite f prev t cfg u out (state :: states).

Theorem finite_exact f prev t cfg u out states :
  linked -> aligned f prev t cfg u ->
  (finite f prev t cfg u out states <-> MachineTrace.Derives all f prev t out states).
Proof.
  intros ready initial. split.
  - clear initial. intros run. induction run as
      [f prev t cfg u out [_ [good _]] [move _]|
       f prev t cfg u g stack state next v out states here [move _] rest ih].
    + cbn [MachineTrace.Derives]. rewrite (M.replay_step _ _ _ _ _ _ _ good move). auto.
    + destruct here as [_ [good _]]. cbn [MachineTrace.Derives].
      rewrite (M.replay_step _ _ _ _ _ _ _ good move). split; [reflexivity|].
      exact ih.
  - revert f prev t cfg u initial. induction states as [|state states ih];
      intros f prev t cfg u here run; [contradiction|].
    pose proof (progress _ _ _ _ _ ready here) as one.
    cbn [MachineTrace.Derives] in run.
    destruct (step_once all f prev t) as [g stack after|done].
    + destruct run as [-> tail]. destruct one as (next & v & move & there).
      eapply followed; [exact here|exact move|exact (ih _ _ _ _ _ there tail)].
    + destruct run as [-> [-> ->]]. now apply ended.
Qed.

(* One coherent stream of guest or host steps. Each edge carries a
   reduction path, which may be reflexive for administrative work. *)
CoInductive infinite : activation -> list activation -> store -> config -> store_record -> Prop :=
| continues f prev t cfg u g stack state next v :
    aligned f prev t cfg u -> edge f prev t cfg g stack state next ->
    infinite g stack state next v -> infinite f prev t cfg u.

Theorem infinite_exact f prev t cfg u :
  linked -> aligned f prev t cfg u ->
  (infinite f prev t cfg u <-> ~ exists out states, MachineTrace.Derives all f prev t out states).
Proof.
  intros ready initial. split.
  - clear initial. intros stream (out & states & run).
    revert f prev t cfg u stream run. induction states as [|state states ih];
      intros f prev t cfg u stream run; [contradiction|].
    destruct stream as [f prev t cfg u g stack after next v [_ [safe _]] [move _] rest].
    cbn [MachineTrace.Derives] in run. rewrite (M.replay_step _ _ _ _ _ _ _ safe move) in run.
    exact (ih _ _ _ _ _ rest (proj2 run)).
  - revert f prev t cfg u initial. cofix again. intros f prev t cfg u here never.
    pose proof (progress _ _ _ _ _ ready here) as one.
    destruct (step_once all f prev t) as [g stack state|done] eqn:move.
    + destruct one as (next & v & step & there).
      eapply continues; [exact here|exact step|].
      apply (again _ _ _ _ _ there). intros (out & states & run).
      apply never. exists out,(state :: states). cbn [MachineTrace.Derives]. now rewrite move.
    + exfalso. apply never. exists done,[StoreEffects.final_store done].
      cbn [MachineTrace.Derives]. rewrite move. auto.
Qed.

(* Skip only a finite number of empty paths. Each such charge
   strictly decreases the sum over the active and suspended frames. *)
Lemma next_action f prev t cfg u :
  infinite f prev t cfg u ->
  exists mid g stack state next v,
    B.action true (at_channel (output t) cfg) mid /\
    path mid (at_channel (output state) next) /\ infinite g stack state next v.
Proof.
  remember (weight (f::prev)) as n eqn:size. revert f prev t cfg u size.
  induction n as [n ih] using lt_wf_ind. intros f prev t cfg u size stream.
  destruct stream as [f prev t cfg u g stack state next v _ [_ [real|[same smaller]]] rest].
  - destruct real as (mid & step & more). exists mid,g,stack,state,next,v. auto.
  - rewrite same. eapply ih; [rewrite size; exact smaller|reflexivity|exact rest].
Qed.

(* Start at any point in the entry or intervening path. The guarded
   recursive call follows exactly one combined-store action. *)
Theorem productive x f prev t cfg u :
  path x (at_channel (output t) cfg) -> infinite f prev t cfg u -> B.diverges true x.
Proof.
  revert x f prev t cfg u. cofix again. intros x f prev t cfg u steps stream.
  destruct (B.first _ _ _ steps) as [->|(mid & step & more)].
  - destruct (next_action _ _ _ _ _ stream) as (mid & g & stack & state & next & v & step & more & rest).
    eapply B.running; [exact step|]. exact (again _ _ _ _ _ _ more rest).
  - eapply B.running; [exact step|]. exact (again _ _ _ _ _ _ more stream).
Qed.

(* Cutting the stream at any n gives the actual live state and its
   corresponding WasmCert configuration, with every prior charge. *)
Theorem cut_stream n f prev t cfg u :
  infinite f prev t cfg u ->
  exists g stack state next v,
    charged f prev t cfg n g stack state next /\ aligned g stack state next v /\
    MachineTrace.Prefix all f prev t n state /\
    evaluate n all f prev t = (Err (Exhausted,state),0).
Proof.
  revert f prev t cfg u. induction n as [|n ih]; intros f prev t cfg u stream.
  - exists f,prev,t,cfg,u. split; [constructor|]. split; [now inversion stream|now split].
  - destruct stream as [f prev t cfg u g stack after next v
      (_ & safe & _ & fixed & view & active) [step reduced] rest].
    destruct (ih _ _ _ _ _ rest) as
      (last & saved & state & final & z & charges & live' & prefix' & cut).
    exists last,saved,state,final,z. split.
    + eapply charge; [exact fixed|exact view|exact active|exact step|exact (moves_path _ _ _ _ reduced)|exact charges].
    + split; [assumption|]. cbn [MachineTrace.Prefix evaluate].
      rewrite (M.replay_step _ _ _ _ _ _ _ safe step). now split.
Qed.

(* Observation of Exhausted alone cannot characterize an infinite run.
   A terminal resource failure leaves one unused step when retried
   with a budget one larger than the length of the finite trace. *)
Theorem all_cuts f prev t cfg u :
  linked -> aligned f prev t cfg u ->
  (infinite f prev t cfg u <->
   forall n, exists state, evaluate n all f prev t = (Err (Exhausted,state),0)).
Proof.
  intros ready here. split.
  - intros stream n. destruct (cut_stream n _ _ _ _ _ stream)
      as (g & stack & state & next & v & _ & _ & _ & cut). now exists state.
  - intros cuts. apply (proj2 (infinite_exact _ _ _ _ _ ready here)).
    intros (out & states & run).
    destruct (cuts (length states + 1)) as [state cut].
    assert (evaluate (length states + 1) all f prev t = (out,1)) as done.
    { apply MachineTrace.exact. left. now exists states. }
    congruence.
Qed.

Definition raw_call addr args :=
  forall ops m budget, nth_error all (fst addr) = Some m ->
    (match code m with
     | Wasm _ => D.checked ops all (allowance m addr budget)
         (R.initial addr (map word args) (result_tags outputs) s)
     | _ => True
     end) ->
    R.run (D.call_instruction (D.tick ops)) all addr (map word args) s budget =
      run all addr (map word args) s budget.

Lemma raw_entry addr a args cfg :
  linked -> p addr a (Tf (map typeof args) outputs) ->
  aligned (start addr (map word args) (result_tags outputs)) [] s cfg w ->
  raw_call addr args.
Proof.
  intros ready provided here ops m budget loaded steps.
  pose proof (proj1 (registered_at _ _ _ ready provided)) as sig.
  unfold signature in sig. rewrite loaded in sig.
  destruct (nth_error (funcs m) (snd addr)) as [[id ty]|] eqn:decl; [|discriminate].
  injection sig as ->.
  eapply R.entry; [exact loaded|exact decl|].
  unfold R.initial. rewrite <- EntryExecution.initial_frame.
  eapply raw_execution; [exact ready|rewrite EntryExecution.initial_frame; exact here|].
  destruct (code m) eqn:impl; [exact steps| |].
  all: eapply D.host_checked; [exact loaded|congruence].
Qed.

Definition unmetered addr a args :=
  raw_call addr args /\
  let f := start addr (map word args) (result_tags outputs) in
  exists cfg, path (at_channel (output s) (invoke w root a args)) (at_channel (output s) cfg) /\
    aligned f [] s cfg w /\
    (forall out states,
      finite f [] s cfg w out states <-> MachineTrace.Derives all f [] s out states) /\
    (infinite f [] s cfg w <-> ~ exists out states, MachineTrace.Derives all f [] s out states) /\
    (infinite f [] s cfg w <->
      forall n, exists state, evaluate n all f [] s = (Err (Exhausted,state),0)) /\
    (infinite f [] s cfg w -> B.diverges true (at_channel (output s) (invoke w root a args))).

Theorem without_fuel addr a args :
  linked -> C.confined plan quota all s -> StateAccess.agrees s w ->
  p addr a (Tf (map typeof args) outputs) -> unmetered addr a args.
Proof.
  intros ready safe paired provided.
  destruct (begin_call _ _ _ ready safe paired provided) as (cfg & here & enter).
  split; [exact (raw_entry _ _ _ _ ready provided here)|].
  exists cfg. split; [assumption|]. split; [assumption|]. split.
  - intros out states. now apply finite_exact.
  - split; [now apply infinite_exact|]. split; [now apply all_cuts|].
    intros stream. exact (productive _ _ _ _ _ _ enter stream).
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
      ready all final u p /\ C.stage plan pages limit (all,final,snd reply) /\
      unmetered all s w p plan pages root results addr a args.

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
  - split; [|now apply without_fuel].
    eapply C.returned with (out:=fst reply) (addr:=addr) (args:=map word args);
      [exact stage|now unfold reply; destruct (run _ _ _ _ _)].
Qed.
