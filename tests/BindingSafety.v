(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations typing typing_inversion instantiation_spec.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding HostExecution
  MeteredCalls EntryExecution.
From Proof Require CoreInstructions ModuleExecution ModuleValidation Initialization RuntimeImports
  LinkedStartup LinkedStores StoreEffects StateExecution SectionPayloads.
Import ListNotations.
Local Open Scope bool_scope.
Module R := RuntimeImports.
Module A := ImportResolution.ResourceAddresses.
Module L := LinkedStores.
Module E := StoreEffects.
Module V := ModuleValidation.
Module S := LinkedStartup.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* No global or memory instruction in a validated body may fall back to
   the evaluator's default slot. Check this for every instruction in the
   flat code, including dead code and both arms of a conditional. *)
Definition bound (b : bindings) (item : token) :=
  let '(op,raw) := item in
  (35 <= op <= 36 -> IndexDecoding.index raw < length (global_refs b)) /\
  (40 <= op <= 64 -> memory b <> None).

Definition sufficient (ctx : t_context) b :=
  length (tc_global ctx) = length (global_refs b) /\
  (memory b = None -> tc_memory ctx = []).

Definition safe b (bodies : list body) :=
  Forall (fun fn => Forall (bound b) (snd fn)) bodies.

Lemma plain b ctx op raw i ps rs :
  sufficient ctx b -> FunctionBridge.instruction op raw i ->
  be_typing ctx [i] (Tf ps rs) -> bound b (op,bytes raw).
Proof.
  intros [slots mem] ins typed. cbn [bound]. destruct ins; try solve [split; lia].
  - rewrite (proj1 (ControlTargets.decoded _ _ _ H)), <- slots.
    destruct H0 as [[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]]]; try (split; lia).
    + apply Get_global_typing in typed as (t & _ & _ & inside).
      split; [intros _; exact (ssrbool.elimT ssrnat.ltP inside)|lia].
    + apply Set_global_typing in typed as (g & t & found & _).
      split; [intros _; apply nth_error_Some; congruence|lia].
  - apply Current_memory_typing in typed as [exists_mem _]. split; [lia|auto].
  - apply Grow_memory_typing in typed as (ts & exists_mem & _). split; [lia|auto].
  - pose proof (in_combine_l _ _ _ _ H0) as range. apply in_seq in range.
    split; [lia|]. intros _ absent. apply mem in absent.
    apply in_combine_r in H0. cbn [StackTyping.accesses In] in H0.
    repeat destruct H0 as [<-|H0]; try contradiction;
      first [apply Load_typing in typed as (_ & _ & _ & valid & _)|
             apply Store_typing in typed as (_ & valid & _)]; contradiction.
  - apply in_combine_l,in_seq in H. split; lia.
Qed.

Lemma body_safe b tree code :
  FunctionBridge.corresponds tree code ->
  forall ctx ps rs tail, sufficient ctx b -> be_typing ctx code (Tf ps rs) ->
    Forall (bound b) tail -> Forall (bound b) (emit tree tail).
Proof.
  intros pairs. induction pairs as [|op raw i rest code ins _ ih|
    op rs inner rest xs ys opens small _ inside _ next|
    rs yes no rest xs ys zs small _ left _ right _ next];
    intros ctx ps results tail enough typed suffix; cbn [emit]; [assumption| | |].
  - destruct (CoreInstructions.split_code _ _ _ _ _ typed) as (ts & head & more).
    constructor; [eapply plain; eassumption|eapply ih; eassumption].
  - unfold B.Scope in typed.
    destruct (CoreInstructions.split_code _ _ _ _ _ typed) as (ts & head & more).
    pose proof (next _ _ _ _ enough more suffix) as after.
    destruct opens as [-> | [-> | ->]]; constructor; try (cbn [bound]; split; lia).
    + apply Block_typing in head as (_ & _ & _ & sub).
      refine (inside _ _ _ _ _ sub _); [exact enough|constructor; [cbn [bound]; split; lia|assumption]].
    + apply Loop_typing in head as (_ & _ & _ & sub).
      refine (inside _ _ _ _ _ sub _); [exact enough|constructor; [cbn [bound]; split; lia|assumption]].
    + apply If_typing in head as (_ & _ & _ & sub & _).
      refine (inside _ _ _ _ _ sub _); [exact enough|constructor; [cbn [bound]; split; lia|assumption]].
  - destruct (CoreInstructions.split_code _ _ _ _ _ typed) as (ts & head & more).
    apply If_typing in head as (_ & _ & _ & sub & other).
    constructor; [cbn [bound]; split; lia|].
    refine (left _ _ _ _ _ sub _); [exact enough|]. constructor; [cbn [bound]; split; lia|].
    refine (right _ _ _ _ _ other _); [exact enough|]. constructor; [cbn [bound]; split; lia|].
    eapply next; eassumption.
Qed.

Lemma code_safe b ctx defs fs fts :
  sufficient ctx b -> Forall2 same_function defs fs -> Forall2 (module_func_typing ctx) fs fts ->
  safe b (map CodeSection.flatten defs).
Proof.
  intros enough pairs. revert fts.
  induction pairs as [|d f defs fs pair rest ih]; intros fts typed; [constructor|].
  inversion typed as [|f' [ps rs] fs' types valid more]; subst.
  destruct pair as [i groups tree code corr]. destruct valid as [_ [_ legal]].
  constructor; [|eapply ih; eassumption].
  refine (body_safe _ _ _ corr _ _ _ _ _ legal (Forall_nil _)). exact enough.
Qed.

(* Count entries by their WasmCert external type. A function, even a
   host function, never consumes a global or memory index. *)
Lemma one all ms ts b item out ctx ty :
  module_import_typing ctx (imp_desc (import_of item)) ty = true ->
  R.bind_import all ms ts b item = Some out ->
  length (global_refs out) = length (global_refs b) + length (ext_t_globs [ty]) /\
  (memory out = None -> memory b = None /\ ext_t_mems [ty] = []).
Proof.
  destruct item as [[key name] [i|lo hi|lo hi|tag mut]],ty; try discriminate;
    intros _; unfold R.bind_import; cbn [fst snd]; unfold cond;
    repeat match goal with
    | |- context [match ?e with Some _ => _ | None => _ end] => destruct e; [|discriminate]
    | |- context [if ?e then _ else _] => destruct e; [|discriminate]
    end; intros [= <-]; cbn [global_refs memory ext_t_globs ext_t_mems seq.pmap];
    rewrite ?app_length,?Nat.add_0_r; split; try reflexivity; intros absent; try discriminate; auto.
Qed.

Lemma imports all ms ts b items out ctx ins :
  Forall2 (fun imp ty => module_import_typing ctx (imp_desc imp) ty = true) (map import_of items) ins ->
  R.resolve_imports all ms ts b items = Some out ->
  length (global_refs out) = length (global_refs b) + length (ext_t_globs ins) /\
  (memory out = None -> ext_t_mems ins = [] /\ memory b = None).
Proof.
  revert ins b. induction items as [|item items ih]; intros ins b pairs;
    inversion pairs as [|imp ty imps tys ok more]; subst.
  - intros [= <-]. now rewrite Nat.add_0_r; auto.
  - cbn [R.resolve_imports]. destruct (R.bind_import _ _ _ _ _) as [next|] eqn:bound; [|discriminate].
    intros linked. destruct (ih _ _ more linked) as [size mem].
    destruct (one _ _ _ _ _ _ _ _ ok bound) as [first used].
    rewrite size,first. split.
    + rewrite <- Nat.add_assoc. destruct ty; reflexivity.
    + intros absent. destruct (mem absent) as [later none].
      destruct (used none) as [before empty]. destruct ty; try discriminate; split; assumption.
Qed.

Lemma initialized id b s source extra out t :
  Initialization.initialize id b s source extra = Some (out,t) ->
  length (global_refs out) = length (global_refs b) + length (ModuleContext.variables source) /\
  (memory out = None -> memory b = None /\ V.mems source = []).
Proof.
  unfold Initialization.initialize.
  destruct (A.globals _ _ _ _ _) as [[gs values]|] eqn:assigned; [|discriminate].
  destruct (Initialization.entries _ _ _ _ _ _) as [entries|]; [|discriminate].
  destruct (A.memory _ _ _ _ _ _ _ _) as [[ref ms]|] eqn:made; [|discriminate].
  intros [= <- <-]. cbn [global_refs memory]. split.
  - pose proof (f_equal (@length nat) (A.fresh_globals _ _ _ _ _ _ _ assigned)) as size.
    rewrite map_length,seq.size_iota in size. rewrite app_length. now f_equal.
  - intros ->. unfold A.memory in made. unfold V.mems.
    destruct (memory b), (ModuleContext.memory source) as [[| | |]|];
      repeat match type of made with
      | context [match ?x with Some _ => _ | None => _ end] => destruct x; [|discriminate]
      | context [match ?x with [] => _ | _ :: _ => _ end] => destruct x; [|discriminate]
      end; try discriminate; now split.
Qed.

Definition approved source extra :=
  exists input key wasm, S.validation input (L.Declaration key source extra) wasm true.

Lemma decoded source extra : approved source extra ->
  exists input, V.decode UnicodeNames.utf8 (bytes input) = Some (source,extra).
Proof.
  intros (input & key & wasm & _ & ts & fs & gs & es & ds & fts & defs & ins & outs &
    [[xs encoding] _ _ _ _] & _).
  exists input. apply ModuleEncoding.encoding_exact. now exists xs,ts,fts,defs,ins.
Qed.

Theorem install all s d b out t :
  approved (L.source d) (L.sections d) ->
  R.imports all s d = Some b ->
  Initialization.initialize (length all) b s (L.source d) (L.sections d) = Some (out,t) ->
  safe out (ModuleContext.bodies (L.source d)).
Proof.
  intros (input & key & wasm & _ & ts & fs & gs & es & ds & fts & defs & ins & outs &
    [[xs encoding] pairs globals elements data] & -> & _ & _ & legal) bound ready.
  destruct (legal eq_refl) as (types & gts & funcs & _ & _ & gs_ok & _ & _ & _ & imps & _).
  destruct (initialized _ _ _ _ _ _ _ ready) as [local mem].
  unfold R.imports in bound.
  destruct (imports _ _ _ _ _ _ _ _ imps bound) as [size empty].
  pose proof (SectionPayloads.rendered _ _ _ _ _ _ _ _ _ encoding) as emitted.
  cbn [L.source] in emitted,globals. rewrite emitted.
  eapply code_safe; [|exact pairs|exact funcs]. split.
  - cbn [tc_global]. rewrite app_length,local,size,(V.paired_length _ _ _ globals),
      (V.paired_length _ _ _ gs_ok). reflexivity.
  - intros absent. destruct (mem absent) as [none no_local].
    cbn [tc_memory L.source]. rewrite (proj1 (empty none)),no_local. reflexivity.
Qed.

(* Frame the effect of each instruction by the bindings of the module
   that actually executes it, including in an indirect call. *)
Definition framed m s t := StateExecution.outside m s t /\ output t = output s.
Lemma unchanged m s : framed m s s.
Proof. unfold framed,StateExecution.outside. auto. Qed.

Lemma entering m all addr f prev s : framed m s (after (enter all addr f prev s)).
Proof.
  unfold enter,cond. destruct (nth_error all _) as [target|]; [|apply unchanged].
  destruct (nth_error (funcs target) _) as [[i [ps rs]]|]; [|apply unchanged].
  destruct (ltb _ _); apply unchanged.
Qed.

Lemma global_effect m s op bs stack :
  IndexDecoding.index bs < length (global_refs (refs m)) ->
  framed m s (fst (global_step (refs m) s op bs stack)).
Proof.
  intros inside. unfold global_step,E.global_step,cond.
  destruct (BodyStream.eqb op 35); [apply unchanged|].
  pose proof (nth_error_nth' _ (0,0,false) inside) as hit.
  unfold StoreViews.get_or.
  destruct (nth _ _ _) as [[slot tag] mut] eqn:location.
  split; [|reflexivity]. split; [reflexivity|]. intros j apart.
  apply StateExecution.other_global. cbn [fst]. intros ->. apply (apart tag mut).
  exact (nth_error_In _ _ hit).
Qed.

Lemma effect m items all f prev s op bs :
  bound (refs m) (op,bs) -> E.protects s s ->
  framed m s (after (instruction all m items f prev s (op,bs))).
Proof.
  intros [global_ok memory_ok] store. unfold instruction,cond.
  destruct (BodyStream.eqb op 16 || BodyStream.eqb op 17).
  - unfold call,cond. destruct (BodyStream.eqb op 16); [apply entering|].
    destruct (resolve _ _ _ _ _); [apply entering|apply unchanged].
  - destruct (structure op); [apply unchanged|].
    destruct (BodyStream.eqb op 0); [apply unchanged|].
    unfold ordinary,cond. destruct (global op) eqn:variable.
    + apply global_effect,global_ok. apply Bool.orb_true_iff in variable.
      destruct variable; apply Nat.eqb_eq in H; lia.
    + destruct (memory_op op) eqn:access.
      * apply Bool.andb_true_iff in access as [lo hi].
        apply Nat.leb_le in lo,hi. specialize (memory_ok ltac:(lia)).
        destruct (memory (refs m)) as [[slot cap]|] eqn:has; [|contradiction].
        destruct (E.access _ _ _ _ _) as [[t xs]|] eqn:step; [|apply unchanged].
        destruct (E.memory_effect _ _ _ _ _ _ _ _ store step) as (_ & vars & channel & other).
        split; [|exact channel]. split; [|cbn [after]; now rewrite vars].
        intros j apart. apply other. cbn [E.slot_of fst]. intros ->. exact (apart cap has).
      * destruct (NumericSteps.step _ _ _) as [[xs env]|]; apply unchanged.
Qed.

Theorem guest_step all m f prev s bodies :
  nth_error all (fst (address f)) = Some m -> code m = Wasm bodies ->
  safe (refs m) bodies -> E.protects s s ->
  framed m s (after (step_once all f prev s)).
Proof.
  intros here guest valid store. unfold step_once. rewrite here,guest.
  destruct (nth_error bodies _) as [fn|] eqn:body; [|apply unchanged].
  destruct (nth_error (snd fn) _) as [[op bs]|] eqn:item.
  - apply effect; [|assumption].
    apply nth_error_In in body. apply (proj1 (Forall_forall _ _) valid) in body.
    exact (proj1 (Forall_forall _ _) body _ (nth_error_In _ _ item)).
  - destruct prev; apply unchanged.
Qed.
