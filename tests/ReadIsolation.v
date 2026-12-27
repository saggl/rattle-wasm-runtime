(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Proof Require Import IndexDecoding HostExecution MeteredCalls EntryExecution.
From Proof Require BodyStream StoreViews StoreEffects BindingSafety CapabilitySafety MixedExecution.
Import ListNotations.
Module E := StoreEffects.
Module V := StoreViews.
Module C := CapabilitySafety.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Compare only the slots accessible to the executing instances. The page
   allowance is shared and observable through memory.grow. A guest cannot
   inspect even the length of the output unless it calls the writer. *)
Section Isolation.
Variable scope : instance -> Prop.

Record agrees s t : Prop := {
  pages : pages_left s = pages_left t;
  buffers : forall m, scope m -> forall i cap, memory (refs m) = Some (i,cap) ->
    nth_error (memories s) i = nth_error (memories t) i;
  variables : forall m, scope m -> forall i ty mut, In (i,ty,mut) (global_refs (refs m)) ->
    nth_error (globals s) i = nth_error (globals t) i;
  slots : forall m, scope m -> forall i size cap, table (refs m) = Some (i,size,cap) ->
    forall k, slot (rev (entries s)) i k = slot (rev (entries t)) i k;
  channel : forall m, scope m -> code m = Output -> output s = output t
}.

Lemma get {A} (xs ys : list A) i default :
  nth_error xs i = nth_error ys i -> V.get_or xs i default = V.get_or ys i default.
Proof.
  unfold V.get_or. intros same. destruct (nth_error ys i) eqn:hit.
  - now rewrite (nth_error_nth _ _ _ same),(nth_error_nth _ _ _ hit).
  - apply nth_error_None in same,hit. now rewrite !nth_overflow.
Qed.

Lemma set {A} (xs ys : list A) i j x :
  nth_error xs i = nth_error ys i ->
  nth_error (V.set xs j x) i = nth_error (V.set ys j x) i.
Proof.
  assert (forall zs i j, nth_error (V.set zs j x) i =
    option_map (fun y => if Nat.eqb i j then x else y) (nth_error zs i)) as update.
  { intros zs. induction zs; intros [|k] [|l]; try reflexivity.
    - cbn [V.set nth_error]. now destruct (nth_error zs k).
    - apply IHzs. }
  intros same. now rewrite !update,same.
Qed.

Lemma replace s t i m left : agrees s t ->
  agrees (E.replace s i m left) (E.replace t i m left).
Proof.
  intros [_ mem vars tab sink]. constructor; cbn [E.replace E.update memories globals entries output];
    try assumption; [reflexivity|]. intros. apply set. eapply mem; eassumption.
Qed.

Lemma assign s t i v : agrees s t ->
  agrees (E.with_values s (V.set (globals s) i v)) (E.with_values t (V.set (globals t) i v)).
Proof.
  intros [left mem vars tab sink]. constructor;
    cbn [E.with_values memories pages_left globals entries output]; try assumption.
  intros. apply set. eapply vars; eassumption.
Qed.

Inductive outcome_eq : outcome -> outcome -> Prop :=
| returned s t value : agrees s t -> outcome_eq (Ok (s,value)) (Ok (t,value))
| failed s t fault : agrees s t -> outcome_eq (Err (fault,s)) (Err (fault,t)).

Inductive same : transition -> transition -> Prop :=
| moved f prev s t : agrees s t -> same (More f prev s) (More f prev t)
| done x y : outcome_eq x y -> same (Done x) (Done y).

Lemma leaving xs prev s t : agrees s t -> same (leave xs prev s) (leave xs prev t).
Proof. intros view. destruct prev; [constructor; constructor|constructor]; assumption. Qed.

Lemma access m s t op bs stack f prev :
  scope m -> memory (refs m) <> None -> agrees s t ->
  let effect u :=
    match E.access (memory (refs m)) u op bs stack with
    | None => Done (Err (Trap,u))
    | Some (next,xs) => More (update f xs) prev next
    end in
  same (effect s) (effect t).
Proof.
  intros active has view. cbn zeta.
  destruct (memory (refs m)) as [[i cap]|] eqn:ref; [|contradiction].
  unfold E.access,cond. cbn [fst].
  rewrite (get _ _ _ _ (buffers _ _ view m active _ _ ref)).
  destruct (BodyStream.eqb op 63); [now constructor|].
  destruct stack as [|x xs]; [now constructor; constructor|].
  destruct (BodyStream.eqb op 64).
  - unfold E.grow,cond. rewrite (pages _ _ view).
    destruct (_ && _)%bool; constructor; [now apply replace|assumption].
  - destruct (leb op 53).
    + unfold E.load,cond. destruct (leb _ _); [now constructor|now constructor; constructor].
    + destruct xs as [|base rest]; [now constructor; constructor|].
      unfold E.save,cond. rewrite (pages _ _ view).
      destruct (leb _ _); [constructor; now apply replace|now constructor; constructor].
Qed.

Lemma variable m s t op bs stack f prev :
  scope m -> IndexDecoding.index bs < length (global_refs (refs m)) -> agrees s t ->
  let effect u :=
    let next := global_step (refs m) u op bs stack in
    More (update f (snd next)) prev (fst next) in
  same (effect s) (effect t).
Proof.
  intros active inside view. cbn zeta.
  unfold global_step,E.global_step,cond.
  destruct (V.get_or (global_refs _) _ _) as [[i ty] mut] eqn:position. cbn [fst].
  assert (In (i,ty,mut) (global_refs (refs m))) as found by (rewrite <- position; now apply nth_In).
  destruct (BodyStream.eqb op 35).
  - rewrite (get _ _ _ _ (variables _ _ view m active _ _ _ found)).
    now constructor.
  - constructor. now apply assign.
Qed.

Lemma dispatch all m s t j i :
  scope m -> agrees s t -> resolve all m (entries s) j i = resolve all m (entries t) j i.
Proof.
  intros active view. unfold resolve.
  destruct (table (refs m)) as [[[id size] cap]|] eqn:bound; [|reflexivity].
  cbn [fst]. now rewrite (slots _ _ view m active _ _ _ bound).
Qed.

Lemma entering all addr f prev s t :
  agrees s t -> same (enter all addr f prev s) (enter all addr f prev t).
Proof.
  intros view. unfold enter,cond.
  destruct (nth_error _ _) as [m|]; [|now constructor; constructor].
  destruct (nth_error _ _) as [[id [ps rs]]|]; [|now constructor; constructor].
  destruct (ltb _ _); [now constructor|now constructor; constructor].
Qed.

Lemma instruction_eq all m items f prev s t op bs :
  scope m -> BindingSafety.bound (refs m) (op,bs) -> agrees s t ->
  same (instruction all m items f prev s (op,bs)) (instruction all m items f prev t (op,bs)).
Proof.
  intros active [global_ok memory_ok] view. unfold instruction,cond.
  destruct (BodyStream.eqb op 16 || BodyStream.eqb op 17)%bool.
  - unfold call,cond. destruct (BodyStream.eqb op 16); [now apply entering|].
    rewrite (dispatch _ _ _ _ _ _ active view).
    destruct (resolve _ _ _ _ _); [now apply entering|now constructor; constructor].
  - destruct (structure op); [now constructor|].
    destruct (BodyStream.eqb op 0); [now constructor; constructor|].
    unfold ordinary,cond. destruct (global op) eqn:var.
    + apply variable; try assumption. apply global_ok. apply Bool.orb_true_iff in var.
      destruct var; apply Nat.eqb_eq in H; lia.
    + destruct (memory_op op) eqn:mem.
      * apply access; try assumption. apply memory_ok.
        apply Bool.andb_true_iff in mem as [lo hi]. apply Nat.leb_le in lo,hi. lia.
      * destruct (NumericSteps.step _ _ _) as [[xs env]|]; [now constructor|now constructor; constructor].
Qed.

Lemma write_only prev s t x :
  agrees s t -> output s = output t ->
  same (host prev (write s x)) (host prev (write t x)).
Proof.
  intros view equal. unfold write,cond. rewrite equal.
  destruct (output t) as [[cap buf]|]; [|now constructor; constructor].
  destruct (ltb 255 x); [now constructor; constructor|].
  destruct (ltb (length buf) cap); [|now constructor; constructor].
  apply leaving. destruct view. constructor; cbn [pages_left memories globals entries output];
    try assumption. reflexivity.
Qed.

Lemma one_step plan quota all f prev s t :
  C.confined plan quota all s -> agrees s t ->
  (forall m, nth_error all (fst (address f)) = Some m -> scope m) ->
  same (step_once all f prev s) (step_once all f prev t).
Proof.
  intros safe view active. unfold step_once.
  destruct (nth_error all _) as [m|] eqn:here; [|now constructor; constructor].
  specialize (active _ eq_refl).
  pose proof (C.granted _ _ _ _ safe _ _ here) as grant.
  unfold C.permitted in grant. destruct (code m) as [bodies|data|] eqn:impl.
  - destruct (nth_error bodies _) as [fn|] eqn:body; [|now constructor; constructor].
    destruct (nth_error (snd fn) _) as [[op bs]|] eqn:item; [|now apply leaving].
    apply instruction_eq; try assumption.
    apply nth_error_In in body. apply (proj1 (Forall_forall _ _) grant) in body.
    exact (proj1 (Forall_forall _ _) body _ (nth_error_In _ _ item)).
  - unfold read,cond. destruct (ltb _ _); [now apply leaving|now constructor; constructor].
  - apply write_only; [assumption|exact (channel _ _ view m active impl)].
Qed.

(* Include only instances actually entered before the fuel cut. In
   particular, listing another module as a provider or storing a function
   in a table does not by itself make its private state observable. *)
Definition visits all f prev s n :=
  forall k g saved u, k < n -> prefix all f prev s k g saved u ->
    forall m, nth_error all (fst (address g)) = Some m -> scope m.

Theorem execution plan quota all n :
  forall f prev s t, C.confined plan quota all s -> agrees s t -> visits all f prev s n ->
    let left := evaluate n all f prev s in let right := evaluate n all f prev t in
    snd left = snd right /\ outcome_eq (fst left) (fst right).
Proof.
  induction n as [|n ih]; intros f prev s t safe view visited.
  - split; [reflexivity|now constructor].
  - pose proof (one_step _ _ _ f prev _ _ safe view (visited 0 _ _ _ (Nat.lt_0_succ _) (zero_steps _ _ _ _)))
      as move.
    cbn [evaluate]. destruct (step_once all f prev s) as [g saved u|out] eqn:first;
      inversion move; subst.
    + eapply ih; [eapply MixedExecution.advance; eassumption|eassumption|].
      intros k h stack v inside path. apply (visited (S k) h stack v); [lia|].
      eapply more_steps; eassumption.
    + now split.
Qed.
End Isolation.

Definition enters all addr args s budget m :=
  exists owner id ps rs size,
    nth_error all (fst addr) = Some owner /\
    nth_error (funcs owner) (snd addr) = Some (id,(ps,rs)) /\
    code_size (code owner) (snd addr) = Some size /\ accepts ps args = true /\
    exists k g saved u, k < allowance owner addr budget /\
      prefix all (start addr args rs) [] s k g saved u /\
      nth_error all (fst (address g)) = Some m.

Theorem call plan quota all addr args s budget t :
  C.confined plan quota all s ->
  let scope := enters all addr args s budget in
  agrees scope s t ->
  let a := run all addr args s budget in let b := run all addr args t budget in
  snd a = snd b /\ outcome_eq scope (fst a) (fst b).
Proof.
  intros safe scope view.
  destruct (nth_error all (fst addr)) as [m|] eqn:here;
    [|unfold run; rewrite !lookup,here; split; [reflexivity|now constructor]].
  destruct (nth_error (funcs m) (snd addr)) as [[id [ps rs]]|] eqn:found;
    [|unfold run; rewrite !lookup,here,!lookup,found; split; [reflexivity|now constructor]].
  destruct (code_size (code m) (snd addr)) as [n|] eqn:size;
    [|unfold run; rewrite !lookup,here,!lookup,found,size; split; [reflexivity|now constructor]].
  destruct (accepts ps args) eqn:valid;
    [|unfold run; rewrite !lookup,here,!lookup,found,size,valid; split; [reflexivity|now constructor]].
  rewrite (entry _ _ _ _ _ _ _ s _ _ here found size valid),
    (entry _ _ _ _ _ _ _ t _ _ here found size valid).
  assert (visits scope all (start addr args rs) [] s (allowance m addr budget)) as seen.
  { intros k g saved u inside path target hit. exists m,id,ps,rs,n.
    do 4 (split; [assumption|]). now exists k,g,saved,u. }
  destruct (execution _ _ _ _ _ _ _ _ _ safe view seen) as [fuel result].
  destruct budget as [limit spent]. unfold expected. cbn [fst snd]. split; [rewrite fuel; reflexivity|exact result].
Qed.

Definition isolated plan quota limit :=
  forall all s budget, C.stage plan quota limit (all,s,budget) ->
  forall addr args t,
    let scope := enters all addr args s budget in
    agrees scope s t ->
    let a := run all addr args s budget in let b := run all addr args t budget in
    snd a = snd b /\ outcome_eq scope (fst a) (fst b).

Corollary staged plan quota limit :
  Forall C.suitable plan -> isolated plan quota limit.
Proof.
  intros valid all s budget stage addr args t.
  exact (call _ _ _ addr args _ budget t (proj1 (C.stages _ _ _ _ valid stage))).
Qed.
