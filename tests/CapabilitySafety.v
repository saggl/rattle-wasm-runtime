(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Proof Require Import IndexDecoding ContextDecoding HostExecution MeteredCalls EntryExecution.
From Proof Require LinkedStartup LinkedRequests Requests Initialization StoreEffects
  BindingSafety StoreViews LinkedAllocation RuntimeImports LinkedStores Instantiation.
Import ListNotations.
Module S := LinkedStartup.
Module Q := Requests.
Module I := Initialization.
Module P := LinkedAllocation.
Module A := ImportResolution.ResourceAddresses.
Module B := RuntimeImports.
Module L := LinkedStores.
Module E := StoreEffects.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Resource accounting across a link does not require the providers to
   be Wasm modules. A newly declared memory is always a fresh allocation,
   even when this module also imports a host function. *)
Lemma non_memory all ms ts b item out :
  ContextDecoding.matches Memories (descriptor_of item) = false ->
  B.bind_import all ms ts b item = Some out -> memory out = memory b.
Proof.
  destruct item as [[module_name field] [i|lo hi|lo hi|tag mut]]; try discriminate;
    intros _; unfold B.bind_import; cbn [fst snd]; unfold cond;
    repeat match goal with
    | |- context [match ?e with Some _ => _ | None => _ end] => destruct e; [|discriminate]
    | |- context [if ?e then _ else _] => destruct e; [|discriminate]
    end; now intros [= <-].
Qed.

Lemma no_memory all ms ts xs b out :
  ContextDecoding.count Memories xs = 0 ->
  B.resolve_imports all ms ts b xs = Some out -> memory out = memory b.
Proof.
  revert b. induction xs as [|item xs ih]; intros b empty; [now intros [= <-]|].
  cbn [ContextDecoding.count] in empty. unfold cond in empty.
  destruct (ContextDecoding.matches Memories (descriptor_of item)) eqn:absent; [discriminate|].
  cbn [B.resolve_imports]. destruct (B.bind_import _ _ _ _ _) as [next|] eqn:found; [|discriminate].
  intros bound. now rewrite (ih next empty bound),(non_memory _ _ _ _ _ _ absent found).
Qed.

Definition decoded source extra := exists input,
  ModuleValidation.decode UnicodeNames.utf8 (bytes input) = Some (source,extra).

Lemma fresh_memory all s source extra b lo hi :
  decoded source extra ->
  B.resolve_imports all (memories s) (ModuleContext.signatures source) I.fresh
    (ModuleContext.linked source) = Some b ->
  ModuleContext.memory source = Some (Memory lo hi) -> memory b = None.
Proof.
  intros [input hit] bound local.
  destruct (ModuleValidation.project_sections _ _ _ _ hit) as [context _].
  apply ModuleContext.context_from_bytes in context.
  destruct context as (xs & tfs & fts & fs & defs & ins & gs & _ & (_ & _ & read & _) & _).
  destruct (unique_resource _ _ _ _ read) as [at_most _].
  rewrite local in at_most. cbn [as_list length] in at_most.
  assert (ContextDecoding.count Memories (ModuleContext.linked source) = 0) as none by lia.
  exact (no_memory _ _ _ _ _ _ none bound).
Qed.

Lemma image m refs words parts t :
  E.valid m -> I.image m refs words parts = Some t ->
  E.valid t /\ fst t = fst m.
Proof.
  intros [size [cap zero]]. unfold I.image.
  destruct (SegmentPlacement.place _ _ _ _ _ _) as [writes|] eqn:placed; [|discriminate].
  intros [= <-]. split; [|destruct m as [[n k] p]; reflexivity]. split; [exact size|]. split; [exact cap|].
  eapply L.committed_tail; [|exact zero|exact (StoreViews.prepared _ _ _ _ _ _ _ placed)].
  rewrite Nat.mul_comm. now apply L.size_bound.
Qed.

Lemma new lo hi :
  lo <= I.ceiling hi -> I.ceiling hi <= 65536 ->
  E.valid (lo,I.ceiling hi,[]).
Proof.
  intros low high. split; [exact (Nat.le_trans _ _ _ low high)|]. split; [exact low|].
  intros i _. change (StoreViews.read_byte [] i = 0).
  unfold StoreViews.read_byte,StoreViews.get_or.
  destruct (i / 65536),(i mod 65536); reflexivity.
Qed.

Lemma memories_valid ms imported d refs words parts mem next :
  Forall E.valid ms -> I.bounds_ok d ->
  (forall lo hi, d = Some (Memory lo hi) -> imported = None) ->
  A.memory I.image StoreViews.set imported d ms refs words parts = Some (mem,next) ->
  Forall E.valid next /\ map fst next = map fst ms ++ P.headers d.
Proof.
  intros valid limits fresh. destruct imported as [[k cap]|].
  - assert (P.headers d = []) as none.
    { destruct d as [[i|lo hi|lo hi|tag mut]|]; try reflexivity. specialize (fresh lo hi eq_refl).
      discriminate. }
    cbn [A.memory fst]. destruct (nth_error (A:=A.linear) ms k) as [m|] eqn:found; [|discriminate].
    destruct (I.image _ _ _ _) as [after|] eqn:placed; [|discriminate].
    intros [= _ <-]. rewrite none,app_nil_r.
    pose proof (proj1 (Forall_forall _ _) valid m (nth_error_In _ _ found)) as good.
    destruct (image _ _ _ _ _ good placed) as [safe same].
    split; [|now apply P.same_header with (m:=m)].
    clear -valid safe found. revert k found. induction valid; intros [|k] found; try discriminate;
      cbn [StoreViews.set]; constructor; eauto.
  - destruct d as [[i|lo hi|lo hi|tag mut]|]; try (destruct parts; [now intros [= <- <-]; rewrite app_nil_r|discriminate]).
    destruct (limits lo hi eq_refl) as [low high].
    cbn [A.memory]. fold (I.ceiling hi).
    destruct (I.image _ _ _ _) as [after|] eqn:placed; [|discriminate].
    intros [= _ <-]. destruct (image _ _ _ _ _ (new _ _ low high) placed) as [safe same].
    split; [apply Forall_app; split; [assumption|now constructor]|].
    rewrite map_app. f_equal. exact (f_equal (fun pair => [pair]) same).
Qed.

Lemma allocation all s source extra b pages out t :
  decoded source extra -> Forall E.valid (memories s) ->
  B.resolve_imports all (memories s) (ModuleContext.signatures source) I.fresh
    (ModuleContext.linked source) = Some b ->
  I.budget (ModuleContext.memory source) (pages_left s) = Some pages ->
  I.initialize (length all) b s source extra = Some (out,t) ->
  Forall E.valid (memories t) /\ E.budget (P.reserved t pages) = E.budget s /\
    output t = output s.
Proof.
  intros input valid resolved enough.
  pose proof (fun lo hi => fresh_memory _ _ _ _ _ lo hi input resolved) as fresh.
  destruct input as [input decoded_ok].
  unfold I.initialize. cbn zeta.
  destruct (A.globals _ _ _ _ _) as [[new vals]|]; [|discriminate].
  destruct (I.entries _ _ _ _ _ _) as [writes|]; [|discriminate].
  destruct (A.memory _ _ _ _ _ _ _ _) as [[ref ms]|] eqn:written; [|discriminate].
  intros [= <- <-].
  destruct (memories_valid _ _ _ _ _ _ _ _ valid (I.decoded_bounds _ _ _ decoded_ok) fresh written)
    as [ok headers].
  split; [exact ok|]. split; [|reflexivity].
  unfold I.budget,cond,ltb in enough. destruct (Nat.ltb _ _) eqn:fits; [discriminate|].
  injection enough as <-. apply Nat.ltb_ge in fits. now apply P.charge.
Qed.

Definition octets := Forall (fun n => n < 256).
Definition sources := list (list nat * S.provider).
Definition permitted (plan : sources) (c : channel) i m :=
  match code m with
  | Wasm bodies => BindingSafety.safe (refs m) bodies
  | Input data => nth_error plan i = Some (name m,S.Bytes data) /\
      octets data /\ length data <= 4294967295
  | Output => exists limit buf, nth_error plan i = Some (name m,S.Sink limit) /\
      c = Some (limit,buf)
  end.

(* Both directions matter. A host instruction can only use a capability
   supplied at that index. Conversely a live output channel always has
   an installed writer and retains its original limit. *)
Record confined (plan : sources) quota all s : Prop := {
  granted : forall i m, nth_error all i = Some m -> permitted plan (output s) i m;
  writer : forall limit buf, output s = Some (limit,buf) ->
    length buf <= limit /\ octets buf /\
    exists i key, nth_error plan i = Some (key,S.Sink limit) /\
      nth_error all i = Some (S.output_instance key);
  images : Forall E.valid (memories s);
  total : E.budget s = quota
}.

Definition metered limit (budget : fuel) :=
  fst budget = limit /\ snd budget < 2 ^ 64 /\
  forall n, limit = Some n -> snd budget <= n.

Lemma initial plan quota : confined plan quota [] (I.empty quota).
Proof.
  constructor; [intros [|i] m bad; discriminate|discriminate|constructor|reflexivity].
Qed.

Lemma fresh_fuel limit : metered limit (limit,0).
Proof.
  split; [reflexivity|]. split; [apply Nat.neq_0_lt_0,Nat.pow_nonzero; discriminate|].
  intros. apply Nat.le_0_l.
Qed.

Lemma capacity plan quota all s :
  confined plan quota all s -> forall limit buf, output s = Some (limit,buf) -> length buf <= limit.
Proof. intros safe limit buf out. exact (proj1 (writer _ _ _ _ safe _ _ out)). Qed.

Lemma preserve plan quota all s t :
  confined plan quota all s -> E.protects s t -> confined plan quota all t.
Proof.
  intros [grants installed valid amount] safe.
  pose proof (E.permission _ _ safe) as allowed. constructor.
  - intros i m hit. specialize (grants i m hit).
    unfold permitted in *. destruct (code m); try assumption.
    destruct grants as (limit & buf & found & out). rewrite out in allowed.
    destruct allowed as (extra & done & _). now exists limit,(buf ++ extra).
  - intros limit buf out.
    destruct (output s) as [[cap old]|] eqn:start; [|unfold E.allowed in allowed; congruence].
    destruct allowed as (extra & done & size & good). rewrite done in out. injection out as <- <-.
    destruct (installed cap old eq_refl) as [_ [was source]].
    split; [exact size|]. split; [now apply Forall_app|exact source].
  - exact (E.sound _ _ safe).
  - now rewrite (E.balanced _ _ safe).
Qed.

Definition argument f := StoreViews.get_or (arguments f) 0 0.
Definition read_result s data x :=
  match nth_error data x with Some n => Ok (s,Some n) | None => Err (Trap,s) end.

Lemma read_exact s data x : read s data x = read_result s data x.
Proof.
  unfold read_result,read,cond,ltb.
  destruct (nth_error data x) as [n|] eqn:lookup.
  - assert (x < length data) as inside by (apply nth_error_Some; congruence).
    unfold StoreViews.get_or. now rewrite (proj2 (Nat.ltb_lt _ _) inside),(nth_error_nth _ _ 0 lookup).
  - apply nth_error_None in lookup. now rewrite (proj2 (Nat.ltb_ge _ _) lookup).
Qed.

Definition write_result s limit buf x :=
  if Nat.ltb x 256 then
    if Nat.ltb (length buf) limit then
      Ok (shared (memories s) (pages_left s) (globals s) (entries s) (Some (limit,buf ++ [x])),None)
    else Err (Exhausted,s)
  else Err (Trap,s).

(* Inspect the actual frame selected by dispatch. The first case reads
   only the byte at the supplied index. A successful write appends one
   byte. Neither operation has access to a guest memory or a global. *)
Definition authorized plan all f prev s :=
  let i := fst (address f) in let x := argument f in
  forall m, nth_error all i = Some m ->
    match code m with
    | Wasm _ => BindingSafety.framed m s (after (step_once all f prev s))
    | Input data =>
        nth_error plan i = Some (name m,S.Bytes data) /\ octets data /\
        step_once all f prev s = host prev (read_result s data x)
    | Output =>
        exists limit buf, nth_error plan i = Some (name m,S.Sink limit) /\
          output s = Some (limit,buf) /\
          step_once all f prev s = host prev (write_result s limit buf x)
    end.

Lemma authorize plan quota all f prev s :
  confined plan quota all s -> authorized plan all f prev s.
Proof.
  intros safe. unfold authorized. intros m hit. set (i := fst (address f)) in *.
  set (x := argument f) in *.
  pose proof (granted _ _ _ _ safe i m hit) as grant.
  unfold permitted in grant. destruct (code m) as [bodies|data|] eqn:impl.
  - eapply BindingSafety.guest_step; [exact hit|exact impl|exact grant|].
    apply E.initial; [exact (images _ _ _ _ safe)|exact (capacity _ _ _ _ safe)].
  - unfold step_once. fold i. rewrite hit,impl.
    destruct grant as [source [valid _]]. split; [assumption|]. split; [assumption|].
    now rewrite read_exact.
  - unfold step_once. fold i. rewrite hit,impl.
    destruct grant as (limit & buf & source & out).
    exists limit,buf. split; [assumption|]. split; [assumption|].
    assert (present : output s <> None) by congruence.
    rewrite (proj2 (write_agrees s _) (or_introl present)).
    unfold write_byte,write_result,cond,ltb. rewrite out. unfold argument in x. fold x.
    destruct (255 <? x) eqn:big, (x <? 256) eqn:fits; try reflexivity;
      apply Nat.ltb_lt in big || apply Nat.ltb_ge in big;
      apply Nat.ltb_lt in fits || apply Nat.ltb_ge in fits; lia.
Qed.

Theorem prefix plan quota all f prev s n last saved t :
  confined plan quota all s -> MeteredCalls.prefix all f prev s n last saved t ->
  confined plan quota all t /\ authorized plan all last saved t /\
    E.allowed (output s) (output t).
Proof.
  intros safe path.
  assert (protected all s s) as initial.
  { split; [apply E.initial; [exact (images _ _ _ _ safe)|exact (capacity _ _ _ _ safe)]|auto]. }
  pose proof (proj1 (prefix_safety _ _ _ _ _ _ _ _ _ path initial)) as kept.
  pose proof (preserve _ _ _ _ _ safe kept) as final.
  exact (conj final (conj (authorize _ _ _ _ _ _ final) (E.permission _ _ kept))).
Qed.

Lemma billed_limit limit budget m addr steps :
  metered limit budget -> steps <= allowance m addr budget ->
  metered limit (billed (fst budget) (snd budget) steps) /\
    snd budget <= snd (billed (fst budget) (snd budget) steps).
Proof.
  destruct budget as [cap spent]. intros [<- [small enough]] cost.
  unfold metered,billed. cbn [fst snd] in *.
  split; [split; [reflexivity|]; split|].
  - lia.
  - intros n ->. specialize (enough n eq_refl). cbn [allowance] in cost. lia.
  - lia.
Qed.

Definition session_ok plan quota limit (state : S.session) :=
  let '(all,s,budget) := state in confined plan quota all s /\ metered limit budget.

Theorem call plan quota limit all addr args s budget out left :
  session_ok plan quota limit (all,s,budget) ->
  run all addr args s budget = (out,left) ->
  session_ok plan quota limit (all,E.final_store out,left) /\
  E.allowed (output s) (output (E.final_store out)) /\ snd budget <= snd left.
Proof.
  intros [safe clock] ran.
  pose proof (run_safety all addr args s budget (images _ _ _ _ safe) (capacity _ _ _ _ safe)) as done.
  rewrite ran in done. destruct done as [[kept _] status].
  enough (metered limit left /\ snd budget <= snd left) as [spent bound].
  { exact (conj (conj (preserve _ _ _ _ _ safe kept) spent) (conj (E.permission _ _ kept) bound)). }
  destruct status as [[= -> ->]|(m & id & ps & rs & n & _ & _ & _ & _ &
    k & g & saved & t & _ & _ & [[-> [= -> ->]]|[within [_ billed]]])].
  - now split.
  - eapply billed_limit; [assumption|apply Nat.le_refl].
  - cbn [snd] in billed. rewrite billed. exact (billed_limit _ _ m addr (S k) clock within).
Qed.

Lemma newest {X} (xs : list X) x i y :
  nth_error (xs ++ [x]) i = Some y ->
  nth_error xs i = Some y \/ (i = length xs /\ x = y).
Proof.
  destruct (lt_dec i (length xs)) as [early|last]; [now rewrite nth_error_app1 by assumption; auto|].
  rewrite nth_error_app2 by lia. destruct (i - length xs) as [|[|j]] eqn:diff; try discriminate.
  intros [= ->]. right. split; [lia|reflexivity].
Qed.

Lemma extend plan quota all s m t :
  confined plan quota all s -> Forall E.valid (memories t) ->
  E.budget t = E.budget s -> output t = output s ->
  permitted plan (output s) (length all) m ->
  confined plan quota (all ++ [m]) t.
Proof.
  intros [grants installed valid amount] safe balance channel grant. constructor.
  - intros i target hit. rewrite channel. apply newest in hit as [old|[-> <-]]; auto.
  - intros limit buf. rewrite channel. intros hit.
    destruct (installed _ _ hit) as [size [good (i & key & source & here)]].
    split; [exact size|]. split; [exact good|].
    exists i,key. split; [exact source|]. rewrite nth_error_app1; [assumption|].
    apply nth_error_Some. congruence.
  - exact safe.
  - congruence.
Qed.

Lemma input_provider plan quota limit all s budget key data next :
  session_ok plan quota limit (all,s,budget) ->
  nth_error plan (length all) = Some (key,S.Bytes data) -> octets data ->
  S.input_provider (all,s,budget) key data = S.Loaded next ->
  session_ok plan quota limit next /\ length (fst (fst next)) = S (length all).
Proof.
  intros [safe clock] source good. unfold S.input_provider,cond,ltb.
  destruct (Nat.ltb _ _) eqn:size; [discriminate|]. apply Nat.ltb_ge in size.
  intros [= <-]. split; [|cbn [fst]; rewrite app_length; cbn [length]; lia].
  split; [|exact clock]. eapply extend; [exact safe|exact (images _ _ _ _ safe)|reflexivity|reflexivity|].
  exact (conj source (conj good size)).
Qed.

Lemma output_provider plan quota limit all s budget key cap next :
  session_ok plan quota limit (all,s,budget) ->
  nth_error plan (length all) = Some (key,S.Sink cap) ->
  S.output_provider (all,s,budget) key cap = S.Loaded next ->
  session_ok plan quota limit next /\ length (fst (fst next)) = S (length all).
Proof.
  intros [[grants installed valid amount] clock] source. unfold S.output_provider.
  destruct (output s) eqn:empty; [discriminate|]. intros [= <-].
  split; [|cbn [fst]; rewrite app_length; cbn [length]; lia].
  split; [|exact clock]. constructor.
  - intros i target hit. apply newest in hit as [old|[-> <-]].
    + specialize (grants _ _ old). unfold permitted in *. destruct (code target); try assumption.
      destruct grants as (? & ? & _ & bad). discriminate.
    + exists cap,[]. now split.
  - intros n buf [= <- <-]. split; [apply Nat.le_0_l|]. split; [constructor|].
    exists (length all),key. split; [assumption|].
    now rewrite nth_error_app2,Nat.sub_diag by lia.
  - exact valid.
  - exact amount.
Qed.

Lemma before_start plan quota all s d next t :
  confined plan quota all s ->
  BindingSafety.approved (L.source d) (L.sections d) ->
  B.install all s d = Some (next,t) -> confined plan quota next t.
Proof.
  intros state valid. unfold B.install.
  destruct (B.imports all s d) as [b|] eqn:imports; [|discriminate].
  destruct (I.budget _ _) as [pages|] eqn:fits; [|discriminate].
  destruct (I.initialize _ _ _ _ _) as [[out u]|] eqn:init; [|discriminate].
  intros [= <- <-].
  destruct (allocation _ _ _ _ _ _ _ _ (BindingSafety.decoded _ _ valid)
    (images _ _ _ _ state) imports fits init)
    as [ok [balance channel]].
  eapply extend; [exact state|exact ok|exact balance|exact channel|].
  exact (BindingSafety.install _ _ _ _ _ _ valid imports init).
Qed.

Lemma installed plan quota limit all s budget id b extra mode next :
  session_ok plan quota limit (all,s,budget) ->
  S.installed all s budget id b extra mode = S.Loaded next ->
  session_ok plan quota limit next /\ fst (fst next) = all.
Proof.
  intros safe. unfold S.installed.
  destruct mode; [| |discriminate]; destruct (ModuleValidation.startup extra) as [i|];
    try discriminate; try solve [intros [= <-]; now split].
  all: destruct (run _ _ _ _ _) as [out left] eqn:ran;
    pose proof (proj1 (call _ _ _ _ _ _ _ _ _ _ safe ran)) as after;
    destruct out as [[t value]|[[] t]]; try discriminate; intros [= <-]; now split.
Qed.

Definition admissible (input : S.payload) :=
  match input with None => True | Some (source,extra) => BindingSafety.approved source extra end.

(* Separate allocation from execution so that the start function can
   be checked from the store it actually receives. Only a page shortage
   is exhaustion. Failed imports and bad segments are link failures. *)
Inductive placement :=
| Rejected
| Short
| Ready : bindings -> store -> placement.

Definition prepare all s d :=
  match B.imports all s d with
  | None => Rejected
  | Some imported =>
    match I.budget (ModuleContext.memory (L.source d)) (pages_left s) with
    | None => Short
    | Some pages =>
      match I.initialize (length all) imported s (L.source d) (L.sections d) with
      | None => Rejected
      | Some (b,t) => Ready b (P.reserved t pages)
      end
    end
  end.

Lemma prepared all s budget d mode :
  match prepare all s d with
  | Rejected => S.load all s budget d mode = S.missing all s budget mode
  | Short => S.load all s budget d mode = S.Failed Exhausted
  | Ready b t => B.install all s d = Some (S.append all d b,t) /\
      S.load all s budget d mode = S.installed (S.append all d b) t budget (length all) b (L.sections d) mode
  end.
Proof.
  unfold prepare. destruct (B.imports all s d) as [b|] eqn:imports; [|now apply S.unavailable].
  destruct (I.budget _ _) as [pages|] eqn:fits.
  2: { unfold I.budget,cond,ltb in fits. destruct (Nat.ltb _ _) eqn:short; [|discriminate].
       apply Nat.ltb_lt in short. now apply (S.limited _ _ _ _ _ _ imports). }
  destruct (I.initialize _ _ _ _ _) as [[out t]|] eqn:init.
  - assert (B.install all s d = Some (S.append all d out,P.reserved t pages)) as made
      by (unfold B.install; now rewrite imports,fits,init).
    split; [assumption|now apply S.initialized].
  - unfold S.load,S.instantiate. unfold B.imports,I.fresh in imports. now rewrite imports,fits,init.
Qed.

Lemma instantiate plan quota limit all s budget key input mode next :
  session_ok plan quota limit (all,s,budget) ->
  admissible input ->
  S.instantiate all s budget key input mode = S.Loaded next ->
  session_ok plan quota limit next /\
  (mode = Instantiation.Success -> length (fst (fst next)) = S (length all)).
Proof.
  intros safe. destruct input as [[source extra]|]; [|discriminate].
  intros valid. set (d := L.Declaration key source extra).
  change (S.instantiate all s budget key (Some (source,extra)) mode) with (S.load all s budget d mode).
  pose proof (prepared all s budget d mode) as start.
  destruct (prepare all s d) as [| |out t].
  - rewrite start. destruct mode; try discriminate. intros [= <-]. split; [exact safe|discriminate].
  - now rewrite start.
  - destruct start as [made ->].
    destruct safe as [state clock].
    assert (session_ok plan quota limit (S.append all d out,t,budget)) as start.
    { split; [exact (before_start _ _ _ _ d _ _ state valid made)|exact clock]. }
    intros got. destruct (installed _ _ _ _ _ _ _ _ _ _ _ start got) as [after ->].
    split; [assumption|]. intros _. unfold S.append. rewrite app_length. cbn [length]. lia.
Qed.

Definition suitable (item : list nat * S.provider) :=
  match snd item with
  | S.Bytes data => octets data
  | S.WasmModule input => admissible input
  | S.Sink _ => True
  end.

Lemma providers plan quota limit inputs :
  Forall suitable inputs ->
  forall prior all s budget next,
    (exists rest, plan = prior ++ inputs ++ rest) -> length all = length prior ->
    session_ok plan quota limit (all,s,budget) ->
    S.load_providers (all,s,budget) inputs = S.Loaded next ->
    session_ok plan quota limit next /\ length (fst (fst next)) = length prior + length inputs.
Proof.
  intros good. induction good as [|[key item] rest checked tail ih];
    intros prior all s budget next [later layout] len safe.
  - intros [= <-]. cbn [length fst]. now rewrite Nat.add_0_r.
  - assert (nth_error plan (length all) = Some (key,item)) as offered
      by now rewrite layout,len,nth_error_app2,Nat.sub_diag by lia.
    cbn [S.load_providers fst snd].
    destruct (Q.provider all key all); [discriminate|].
    match goal with
    | |- context [match ?r with S.Failed _ => _ | S.Loaded _ => _ end] =>
        destruct r as [[[current t] remaining]|fault] eqn:added
    end; [|discriminate].
    assert (session_ok plan quota limit (current,t,remaining) /\ length current = S (length all))
      as [state size].
    { destruct item.
      - destruct (instantiate _ _ _ _ _ _ _ _ _ _ safe checked added) as [after size].
        exact (conj after (size eq_refl)).
      - exact (input_provider _ _ _ _ _ _ _ _ _ safe offered checked added).
      - exact (output_provider _ _ _ _ _ _ _ _ _ safe offered added). }
    replace (length prior + length ((key,item) :: rest)) with
      (length (prior ++ [(key,item)]) + length rest) by (rewrite app_length; cbn [length]; lia).
    apply (ih (prior ++ [(key,item)]) current t remaining next); [| |exact state].
    + exists later. now rewrite <- app_assoc.
    + rewrite app_length. cbn [length]. lia.
Qed.

Definition report plan quota limit reply :=
  match reply with
  | Q.Failure _ => True
  | Q.Success (answer,spent,used) =>
      exists all s budget,
        session_ok plan quota limit (all,s,budget) /\
        spent = snd budget /\ used = E.allocated (memories s) /\ used <= quota /\
        match answer with
        | Q.Numbers _ => output s = None
        | Q.Written data =>
            exists i key cap, nth_error plan i = Some (key,S.Sink cap) /\
              nth_error all i = Some (S.output_instance key) /\
              output s = Some (cap,data) /\ length data <= cap /\ octets data
        end
  end.

Theorem requests plan quota limit all main hidden items :
  forall s budget results,
    session_ok plan quota limit (all,s,budget) ->
    report plan quota limit (Q.requests all main hidden s budget quota results items).
Proof.
  induction items as [|[[key args] selector] rest ih]; intros s budget results ready.
  - destruct ready as [safe clock].
    pose proof (total _ _ _ _ safe) as balance. unfold E.budget in balance.
    cbn [Q.requests report]. exists all,s,budget.
    split; [now split|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    destruct (output s) as [[cap buf]|] eqn:out; [|reflexivity].
    destruct (writer _ _ _ _ safe _ _ out) as [size [good (i & key & source & here)]].
    exists i,key,cap. now repeat split.
  - cbn [Q.requests fst snd]. destruct (Q.request_id _ _ _ _) as [id|]; [|exact I].
    destruct (at_index all id) as [m|]; [|exact I].
    destruct args as [xs|]; destruct (Q.exported _ _ _) as [j|]; try exact I.
    + destruct (run _ _ _ _ _) as [[[t value]|failure] left] eqn:ran.
      * apply ih. exact (proj1 (call _ _ _ _ _ _ _ _ _ _ ready ran)).
      * now destruct failure.
    + destruct (Q.read_global _ _ _) as [x|]; [apply ih; exact ready|exact I].
Qed.

Theorem invocation plan input quota limit mode items :
  Forall suitable plan -> admissible input ->
  report plan quota limit (LinkedRequests.invoke plan input mode items limit quota).
Proof.
  intros supplied valid. unfold LinkedRequests.invoke.
  destruct (S.load_providers _ _) as [[[all s] budget]|fault] eqn:loaded; [|exact I].
  pose proof (proj1 (providers plan quota limit plan supplied [] [] (I.empty quota) (limit,0)
    _ (ex_intro _ [] (eq_sym (app_nil_r plan))) eq_refl (conj (initial _ _) (fresh_fuel _)) loaded)) as safe.
  destruct (S.instantiate _ _ _ _ _ _) as [[[next t] remaining]|fault] eqn:start; [|exact I].
  apply requests. exact (proj1 (instantiate _ _ _ _ _ _ _ _ _ _ safe valid start)).
Qed.

(* Include the prefix before each provider, the store between allocation
   and startup, and all later calls. Quantifying over arbitrary addresses
   and arguments also covers the first call that traps or exhausts fuel. *)
Inductive stage (plan : sources) quota limit : S.session -> Prop :=
| linked prior rest next :
    plan = prior ++ rest ->
    S.load_providers ([],I.empty quota,(limit,0)) prior = S.Loaded next ->
    stage plan quota limit next
| allocated all s budget d next t :
    stage plan quota limit (all,s,budget) ->
    BindingSafety.approved (L.source d) (L.sections d) ->
    B.install all s d = Some (next,t) ->
    stage plan quota limit (next,t,budget)
| started all s budget key input mode next :
    stage plan quota limit (all,s,budget) ->
    admissible input ->
    S.instantiate all s budget key input mode = S.Loaded next ->
    stage plan quota limit next
| returned all s budget addr args out remaining :
    stage plan quota limit (all,s,budget) ->
    run all addr args s budget = (out,remaining) ->
    stage plan quota limit (all,E.final_store out,remaining).

Lemma stages plan quota limit state :
  Forall suitable plan -> stage plan quota limit state -> session_ok plan quota limit state.
Proof.
  intros good path. induction path.
  - assert (Forall suitable prior) as valid by (rewrite H,Forall_app in good; tauto).
    exact (proj1 (providers plan quota limit prior valid [] [] (I.empty quota) (limit,0) _
      (ex_intro _ rest H) eq_refl (conj (initial _ _) (fresh_fuel _)) H0)).
  - destruct IHpath as [safe clock]. split; [eapply before_start; eassumption|assumption].
  - exact (proj1 (instantiate _ _ _ _ _ _ _ _ _ _ IHpath H H0)).
  - exact (proj1 (call _ _ _ _ _ _ _ _ _ _ IHpath H)).
Qed.

Definition guarded plan quota limit :=
  forall all s budget, stage plan quota limit (all,s,budget) ->
    session_ok plan quota limit (all,s,budget) /\
    forall f n g saved t, MeteredCalls.prefix all f [] s n g saved t ->
      confined plan quota all t /\ authorized plan all g saved t /\
      E.allowed (output s) (output t) /\ length saved <= 1023.

Theorem guards plan quota limit : Forall suitable plan -> guarded plan quota limit.
Proof.
  intros good all s budget path.
  pose proof (stages _ _ _ _ good path) as ok. split; [assumption|].
  intros f n g saved t steps.
  destruct (prefix _ _ _ _ _ _ _ _ _ _ (proj1 ok) steps) as [safe [access channel]].
  exact (conj safe (conj access (conj channel (proj1 (prefix_bound _ _ _ _ _ _ _ _ steps
    (Nat.le_0_l _)))))).
Qed.

Inductive source :=
| Binary : list Byte.byte -> source
| Buffer : list Byte.byte -> source
| Writer : nat -> source.

Inductive supplied : list nat * source -> list nat * S.provider -> Prop :=
| binary_input key raw item :
    S.validates (key,raw) item -> supplied (key,Binary raw) (S.guest_input item)
| supplied_bytes key raw :
    supplied (key,Buffer raw) (key,S.Bytes (bytes raw))
| output_limit key cap :
    supplied (key,Writer cap) (key,S.Sink cap).

Lemma checked name raw item :
  S.validates (name,raw) item -> admissible (S.checked item).
Proof.
  destruct item as [k|d wasm [|]]; try (intros; exact I).
  intros [_ valid]. destruct d as [key source extra]. now exists raw,key,wasm.
Qed.

Lemma supplied_plan inputs : exists plan, Forall2 supplied inputs plan /\ Forall suitable plan.
Proof.
  induction inputs as [|[key raw] inputs (plan & paired & good)]; [exists []; split; constructor|].
  destruct raw as [input|data|cap].
  - destruct (S.submit key input) as [item ok].
    exists (S.guest_input item :: plan). split; constructor; try assumption.
    + now constructor.
    + exact (checked _ _ _ ok).
  - exists ((key,S.Bytes (bytes data)) :: plan). split; constructor; try assumption; [constructor|].
    change (octets (bytes data)). induction data; [constructor|].
    constructor; [pose proof (Byte.to_nat_bounded a); lia|assumption].
  - exists ((key,S.Sink cap) :: plan). split; constructor; try assumption; [constructor|exact I].
Qed.

Theorem input_origin inputs plan quota all s i m data :
  Forall2 supplied inputs plan -> confined plan quota all s ->
  nth_error all i = Some m -> code m = Input data ->
  exists raw, nth_error inputs i = Some (name m,Buffer raw) /\ data = bytes raw.
Proof.
  intros paired state here implementation.
  pose proof (granted _ _ _ _ state _ _ here) as grant.
  unfold permitted in grant. rewrite implementation in grant.
  destruct (ModuleExecution.paired_right _ _ _ _ _ paired (proj1 grant)) as (raw & hit & source).
  inversion source; subst. eauto.
Qed.

Definition limits (inputs : list (list nat * source)) quota limit reply :=
  match reply with
  | Q.Failure _ => True
  | Q.Success (answer,spent,used) =>
      spent < 2 ^ 64 /\ (forall n, limit = Some n -> spent <= n) /\ used <= quota /\
      match answer with
      | Q.Numbers _ => True
      | Q.Written data =>
          exists i key cap, nth_error inputs i = Some (key,Writer cap) /\
            length data <= cap /\ octets data
      end
  end.

Theorem within_limits inputs plan quota limit reply :
  Forall2 supplied inputs plan -> report plan quota limit reply ->
  limits inputs quota limit reply.
Proof.
  destruct reply as [[[answer spent] used]|fault]; [|now intros].
  intros paired (all & s & budget & [safe [clock [small bound]]] & -> & _ & pages & result).
  cbn [limits]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  destruct answer as [values|data]; [exact I|].
  destruct result as (i & key & cap & grant & _ & _ & fits & good).
  destruct (ModuleExecution.paired_right _ _ _ _ _ paired grant) as (raw & hit & source).
  inversion source; subst. now exists i,key,cap.
Qed.

Theorem from_bytes inputs input :
  exists plan main,
    Forall2 supplied inputs plan /\ S.validates ([],input) main /\
    forall quota limit, guarded plan quota limit /\
      forall mode items,
        let reply := LinkedRequests.invoke plan (S.checked main) mode items limit quota in
        report plan quota limit reply /\ limits inputs quota limit reply.
Proof.
  destruct (supplied_plan inputs) as (plan & bounds & ok).
  destruct (S.submit [] input) as [main valid].
  exists plan,main. split; [assumption|]. split; [assumption|].
  intros quota limit. split; [now apply guards|].
  intros mode items reply.
  assert (report plan quota limit reply) as confirmed
    by (apply invocation; [exact ok|exact (checked _ _ _ valid)]).
  exact (conj confirmed (within_limits _ _ _ _ _ bounds confirmed)).
Qed.

Print Assumptions from_bytes.
