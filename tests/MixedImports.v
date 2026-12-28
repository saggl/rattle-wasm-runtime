(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding
  HostExecution MeteredCalls EntryExecution.
From Proof Require Requests LinkedRequests RuntimeImports Initialization LinkedStores.
Import ListNotations.
Module R := RuntimeImports.
Module Q := Requests.
Module F := ImportResolution.FunctionAddresses.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* A provider is the first instance with this name. The final unnamed
   module may have the same name as an earlier provider. *)
Definition named all key id :=
  exists before m after, all = before ++ m :: after /\
    ~ In key (map name before) /\ name m = key /\ id = length before.

Lemma provider all key id :
  Q.provider all key all = Some id <-> named all key id.
Proof.
  assert (forall tail, Q.provider all key tail = Some id <->
    exists before m after, tail = before ++ m :: after /\
      ~ In key (map name before) /\ name m = key /\ id = length all - length (m :: after)) as find.
  { induction tail as [|a tail ih].
    - split; [discriminate|intros ([|b bs] & m & rest & bad & _); discriminate].
    - cbn [Q.provider]. unfold cond. destruct (ModuleFraming.equal (name a) key) eqn:test.
      + apply ModuleFraming.equal_exact in test. split.
        * intros [= <-]. exists [],a,tail. simpl. tauto.
        * intros ([|b bs] & m & rest & eq & fresh & _ & ->).
          -- injection eq as <- <-. reflexivity.
          -- injection eq as <- _. exfalso. apply fresh. now left.
      + assert (name a <> key) as other by
          (intros same; apply ModuleFraming.equal_exact in same; congruence).
        rewrite ih. split.
        * intros (before & m & after & -> & fresh & hit & pos).
          exists (a :: before),m,after. cbn [map In app]. tauto.
        * intros ([|b bs] & m & after & eq & fresh & hit & pos).
          -- injection eq as <- _. contradiction.
          -- injection eq as <- ->. exists bs,m,after. cbn [map In] in fresh. tauto. }
  rewrite find. unfold named. split; intros (before & m & after & -> & fresh & hit & pos);
    exists before,m,after; repeat split; try assumption; rewrite app_length in *; lia.
Qed.

Definition unique m := NoDup (map ModuleValidation.label (exports m)).
Definition field all (target : nat -> Prop) key kind (x : nat * instance * nat) :=
  let '(id,m,i) := x in
  target id /\ nth_error all id = Some m /\ In (key,kind,i) (exports m).

Lemma fields all target choice key kind :
  Forall unique all -> (forall id, choice = Some id <-> target id) ->
  forall x, LinkedRequests.lookup_at all choice key kind = Some x <-> field all target key kind x.
Proof.
  intros labels select [[id m] i]. unfold field,LinkedRequests.lookup_at. rewrite <- select. split.
  - destruct choice as [j|]; [rewrite lookup|discriminate].
    destruct (nth_error all j) as [p|] eqn:here; [|discriminate].
    destruct (Q.exported _ _ _) as [k|] eqn:hit; [|discriminate].
    intros [= <- <- <-]. split; [reflexivity|]. split; [assumption|now apply Q.export_hit].
  - intros (-> & here & present).
    pose proof (proj1 (Forall_forall _ _) labels m (nth_error_In _ _ here)) as nodup.
    now rewrite lookup,here,(Q.exported_field _ _ _ _ nodup present).
Qed.

Definition target all main hidden selector id :=
  match selector with
  | None => hidden = false /\ id = main
  | Some source => named all source id /\ id < main
  end.

Lemma request all main hidden selector key kind :
  Forall unique all -> forall x,
    LinkedRequests.lookup_field all main hidden selector key kind = Some x <->
    field all (target all main hidden selector) key kind x.
Proof.
  intros valid. apply fields; [exact valid|].
  intros id. destruct selector as [key'|]; cbn [Q.request_id target]; unfold cond,ltb.
  - rewrite <- provider. destruct (Q.provider _ _ _) as [j|]; [|intuition discriminate].
    destruct (Nat.ltb j main) eqn:before.
    + apply Nat.ltb_lt in before. split; [intros [= <-]; auto|tauto].
    + apply Nat.ltb_ge in before. split; [discriminate|intros [[= <-] bad]; lia].
  - destruct hidden; intuition congruence.
Qed.

(* In a failed lookup there must be no witness. In a successful one the
   continuation receives the actual instance and index. *)
Definition choose {A : Type} (p : A -> Prop) (k : A -> Prop) miss :=
  (exists x, p x /\ k x) \/ ((~ exists x, p x) /\ miss).

Lemma choice {A : Type} (p k : A -> Prop) miss (actual : option A) :
  (forall x, actual = Some x <-> p x) ->
  (choose p k miss <-> match actual with Some x => k x | None => miss end).
Proof.
  intros agrees. unfold choose. destruct actual as [x|].
  - assert (p x) as hit by now apply agrees. split.
    + intros [(y & found & ok)|[absent _]].
      * apply agrees in found. now injection found as ->.
      * exfalso. apply absent. now exists x.
    + intros ok. left. now exists x.
  - assert (~ exists x, p x) by (intros [x hit]; apply agrees in hit; discriminate).
    split; [intros [(x & hit & _)|[_ ok]]; [exfalso; now apply H; exists x|exact ok]|tauto].
Qed.

Definition fits size max lo (hi : option nat) :=
  lo <= size /\ forall cap, hi = Some cap -> exists bound, max = Some bound /\ bound <= cap.

Lemma limits size max lo hi : R.within_limits size max lo hi = true <-> fits size max lo hi.
Proof.
  unfold R.within_limits,leb,fits. rewrite Bool.andb_true_iff,Nat.leb_le.
  destruct hi as [cap|],max as [bound|]; try rewrite Nat.leb_le; split; intros [ok bound_ok];
    split; try assumption; try reflexivity; try discriminate.
  - intros c [= <-]. now exists bound.
  - destruct (bound_ok _ eq_refl) as (n & [= <-] & le). exact le.
  - destruct (bound_ok _ eq_refl) as (n & bad & _). discriminate.
Qed.

Lemma function_type all addr sig :
  R.matches_function all addr sig = true <-> signature all addr = Some sig.
Proof.
  rewrite R.matches. unfold MeteredCalls.matches.
  destruct (signature _ _) as [[ps rs]|]; [|split; discriminate].
  destruct sig. rewrite Bool.andb_true_iff,!ModuleFraming.equal_exact. cbn. intuition congruence.
Qed.

(* Imported functions occupy the first indices, in declaration order.
   Every later index counts from the start of the local definitions. *)
Definition address (id : nat) (fs : list (nat * nat)) i target :=
  nth_error fs i = Some target \/ exists j, i = length fs + j /\ target = (id,j).

Lemma address_exact id fs i target :
  address id fs i target <-> Q.func_addr id fs i = target.
Proof.
  unfold address,Q.func_addr. rewrite lookup.
  destruct (nth_error fs i) as [addr|] eqn:hit.
  - assert (i < length fs) by (apply nth_error_Some; congruence).
    split; [intros [[= ->]|(j & bad & _)]; [reflexivity|lia]|now intros ->; left].
  - apply nth_error_None in hit. split.
    + intros [bad|(j & eq & ->)]; [discriminate|]. f_equal. lia.
    + intros <-. right. exists (i - length fs). split; [lia|reflexivity].
Qed.

Definition through id fs i (use : nat * nat -> Prop) :=
  exists target, address id fs i target /\ use target.

Lemma through_exact id fs i use : through id fs i use <-> use (Q.func_addr id fs i).
Proof.
  split.
  - intros (target & at_index & ok). apply address_exact in at_index. now rewrite at_index.
  - intros ok. exists (Q.func_addr id fs i). split; [now apply address_exact|assumption].
Qed.

(* Functions keep their original address through re-exports. A memory is
   checked at its current size, including growth by an earlier start. *)
Definition accepts all (ms : list linear) (ts : list TypingBridge.Indexed.tags)
    b d (x : nat * instance * nat) out :=
  let '(id,m,i) := x in
  match d with
  | Func t =>
      through id (functions (refs m)) i (fun addr =>
        exists sig, nth_error ts t = Some sig /\ signature all addr = Some sig /\
          bind (functions b ++ [addr]) (global_refs b) (table b) (memory b) = out)
  | Table lo hi =>
      exists tab, table (refs m) = Some tab /\ fits (snd (fst tab)) (snd tab) lo hi /\
        bind (functions b) (global_refs b) (Some tab) (memory b) = out
  | Memory lo hi =>
      exists mem actual, memory (refs m) = Some mem /\ nth_error ms (fst mem) = Some actual /\
        fits (fst (fst actual)) (snd mem) lo hi /\
        bind (functions b) (global_refs b) (table b) (Some mem) = out
  | Global tag mut =>
      exists g, nth_error (global_refs (refs m)) i = Some g /\
        snd (fst g) = tag /\ snd g = mut /\
        bind (functions b) (global_refs b ++ [g]) (table b) (memory b) = out
  end.

Definition binding all ms ts b (item : item_type) out :=
  let '(source,key,d) := item in
  choose (field all (named all source) key (ImportResolution.kind d))
    (fun x => accepts all ms ts b d x out) False.

Lemma one all ms ts b item out :
  Forall unique all -> (binding all ms ts b item out <-> R.bind_import all ms ts b item = Some out).
Proof.
  intros valid. destruct item as [[source key] d].
  pose proof (fields all (named all source) _ key (ImportResolution.kind d) valid
    (provider all source)) as hit.
  cbn [binding]. rewrite (choice _ _ _ _ hit).
  unfold R.bind_import,LinkedRequests.lookup_at. cbn [fst snd].
  destruct (Q.provider _ _ _) as [id|]; [|split; [contradiction|discriminate]].
  destruct (at_index _ _) as [m|]; [|split; [contradiction|discriminate]].
  destruct d as [t|lo hi|lo hi|tag mut]; cbn [ImportResolution.kind].
  - destruct (Q.exported _ _ _) as [i|].
    2: { destruct (nth_error ts t); split; solve [contradiction | discriminate]. }
    cbn [option_map accepts]. rewrite through_exact. unfold cond.
    destruct (nth_error ts t) as [sig|]; [|split; [intros (? & bad & _); discriminate|discriminate]].
    split.
    + intros (s & [= <-] & ok & ->). apply function_type in ok. now rewrite ok.
    + destruct (R.matches_function _ _ _) eqn:ok; [|discriminate]. intros [= <-].
      exists sig. split; [reflexivity|]. split; [now apply function_type|reflexivity].
  - destruct (Q.exported _ _ _) as [i|]; [|split; [contradiction|discriminate]].
    cbn [option_map accepts]. unfold cond.
    destruct (table (refs m)) as [tab|]; [|split; [intros (? & bad & _); discriminate|discriminate]].
    split.
    + intros (r & [= <-] & ok & ->). apply limits in ok. now rewrite ok.
    + destruct (R.within_limits _ _ _ _) eqn:ok; [|discriminate]. intros [= <-].
      exists tab. split; [reflexivity|]. split; [now apply limits|reflexivity].
  - destruct (Q.exported _ _ _) as [i|]; [|split; [contradiction|discriminate]].
    cbn [option_map accepts]. unfold cond.
    destruct (memory (refs m)) as [mem|]; [|split; [intros (? & ? & bad & _); discriminate|discriminate]].
    rewrite lookup. split.
    + intros (r & a & [= <-] & -> & ok & ->). apply limits in ok. now rewrite ok.
    + destruct (nth_error ms _) as [a|] eqn:at_mem; [|discriminate].
      destruct (R.within_limits _ _ _ _) eqn:ok; [|discriminate]. intros [= <-].
      exists mem,a. split; [reflexivity|]. split; [assumption|]. split; [now apply limits|reflexivity].
  - destruct (Q.exported _ _ _) as [i|]; [|split; [contradiction|discriminate]].
    cbn [option_map accepts]. unfold cond,eqb. rewrite lookup. split.
    + intros (g & -> & <- & <- & ->). rewrite Nat.eqb_refl. now destruct (snd g).
    + destruct (nth_error _ _) as [g|]; [|discriminate].
      destruct (_ && _)%bool eqn:ok; [|discriminate]. intros [= <-].
      apply Bool.andb_true_iff in ok as [same flag]. apply Nat.eqb_eq in same.
      exists g. split; [reflexivity|]. split; [assumption|]. split; [now destruct (snd g),mut|reflexivity].
Qed.

Fixpoint resolve all ms ts b items out :=
  match items with
  | [] => b = out
  | item :: rest => exists next, binding all ms ts b item next /\ resolve all ms ts next rest out
  end.

Lemma resolved all ms ts items out :
  Forall unique all -> forall b,
    resolve all ms ts b items out <-> R.resolve_imports all ms ts b items = Some out.
Proof.
  intros valid. induction items as [|item rest ih]; intros b; cbn [resolve R.resolve_imports].
  - intuition congruence.
  - split.
    + intros (next & ok & tail). apply one in ok; [now rewrite ok,<- ih|assumption].
    + destruct (R.bind_import _ _ _ _ _) as [next|] eqn:ok; [|discriminate].
      intros tail. exists next. split; [now apply one|now apply ih].
Qed.

Definition imports all s d :=
  resolve all (memories s) (ModuleContext.signatures (LinkedStores.source d))
    Initialization.fresh (ModuleContext.linked (LinkedStores.source d)).

Theorem exact all s d :
  Forall unique all -> forall b, R.imports all s d = Some b <-> imports all s d b.
Proof. intros valid b. symmetry. now apply resolved. Qed.
