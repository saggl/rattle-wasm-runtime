(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem typing interpreter_func.
From Wasm Require type_preservation.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ControlExecution
  HostExecution MeteredCalls EntryExecution.
From Proof Require FunctionExecution FrameSteps NumericSteps NumericExecution LocalValues.
Import ListNotations interpreter_func.EmptyHost.
Local Notation word := GlobalValues.word.
Local Notation words := ControlTargets.words.
Local Notation surround := MemoryExecution.surround.
Local Notation instruction := FunctionBridge.instruction.
Local Open Scope bool_scope.

(* Straight-line segments retain their surrounding stack and leave the
   store untouched. The proof constructs these moves from be_typing. *)
Inductive moves : list token -> list nat -> FrameSteps.environment ->
    list nat -> FrameSteps.environment -> Prop :=
| empty xs env : moves [] xs env xs env
| next op bs tokens xs env ys env' zs final :
    (FrameSteps.pure op || FrameSteps.variable op) = true ->
    NumericSteps.step (op,bs) xs env = Some (ys,env') ->
    moves tokens ys env' zs final ->
    moves ((op,bs)::tokens) xs env zs final.

Lemma append_moves xs ys a e b d c f :
  moves xs a e b d -> moves ys b d c f -> moves (xs ++ ys) a e c f.
Proof.
  intros first second. induction first; [assumption|].
  cbn [app]. econstructor; eauto.
Qed.

(* Each transfer is fetched from the original function at its current pc.
   No step witness or fuel premise is required from the caller. *)
Theorem fetched_moves all m body callers s tokens xs env ys final :
  moves tokens xs env ys final ->
  forall f tail, current all m f body ->
    skipn (pc f) (snd body) = tokens ++ tail ->
    operands f = xs -> locals f = env ->
    (forall n, n <= length tokens -> evaluate n all f callers s = (Err (Exhausted,s),0)) /\
    exists g, prefix all f callers s (length tokens) g callers s /\
      current all m g body /\ skipn (pc g) (snd body) = tail /\
      operands g = ys /\ locals g = final /\ labels g = labels f /\
      returns g = returns f /\ address g = address f.
Proof.
  intros steps. induction steps; intros f tail loaded pos stack local.
  - split; [intros [|n] small; [reflexivity|inversion small]|].
    exists f. split; [constructor|]. auto 8.
  - cbn [app] in pos.
    pose proof (at_cursor _ _ _ _ _ _ loaded pos) as hit.
    destruct (IHsteps (continued f ys env') tail loaded
      (ControlTargets.advance_pc _ _ _ _ pos) eq_refl eq_refl) as [cut (g & run & rest)].
    assert (step : step_once all f callers s = More (continued f ys env') callers s).
    { now rewrite (operand_step _ _ _ _ _ _ _ hit H), stack, local, H0. }
    split.
    + intros [|n] small; [reflexivity|]. cbn [evaluate]. rewrite step.
      apply cut. now apply Nat.succ_le_mono.
    + exists g. split; [|exact rest]. cbn [length]. econstructor; eassumption.
Qed.

Definition encoded (item : token) i :=
  exists op bs, item = (op,bytes bs) /\ instruction op bs i.

Definition agrees C env (ref : datatypes.frame) :=
  map typeof (f_locs ref) = tc_local C /\
  exists sparse args, FrameSteps.reflects env sparse args /\
    LocalValues.represents sparse args ref.

Definition fault item xs env :=
  forall all m f callers s,
    fetched all m f item -> operands f = xs -> locals f = env ->
    step_once all f callers s = Done (Err (Trap,s)).

Definition interrupted tokens xs env cost :=
  exists before item later ys mid,
    tokens = before ++ item :: later /\ cost = S (length before) /\
    moves before xs env ys mid /\ fault item ys mid.

Lemma fault_later tokens extra xs env cost :
  interrupted tokens xs env cost -> interrupted (tokens ++ extra) xs env cost.
Proof.
  intros (before & item & later & ys & mid & -> & -> & steps & stop).
  exists before,item,(later ++ extra),ys,mid. rewrite <- app_assoc. auto.
Qed.

Lemma fault_after left right xs env ys mid cost :
  moves left xs env ys mid -> interrupted right ys mid cost ->
  interrupted (left ++ right) xs env (length left + cost).
Proof.
  intros run (before & item & later & zs & final & -> & -> & steps & stop).
  exists (left ++ before),item,later,zs,final. rewrite app_assoc, app_length.
  split; [reflexivity|]. split; [lia|]. split; [eapply append_moves; eassumption|assumption].
Qed.

Definition simulates C (code : list basic_instruction) (tf : function_type) :=
  let '(Tf ps rs) := tf in
  forall tokens, Forall2 encoded tokens code ->
  forall env ref vs, agrees C env ref -> map typeof vs = ps ->
  forall below tail,
    (exists final after results,
      agrees C final after /\ f_inst after = f_inst ref /\ map typeof results = rs /\
      moves tokens (words (below ++ vs) ++ tail) env (words (below ++ results) ++ tail) final /\
      forall w caller n ls rest,
        reduce_trans (host_instance:=host_instance)
          (body_at w caller ref n ls (surround (below ++ vs) code rest))
          (body_at w caller after n ls (surround (below ++ results) [] rest))) \/
    (existsb NumericExecution.can_trap code = true /\
      (exists cost, interrupted tokens (words (below ++ vs) ++ tail) env cost) /\
      forall w caller n ls rest,
        reduce_trans (host_instance:=host_instance)
          (body_at w caller ref n ls (surround (below ++ vs) code rest))
          (tt,w,caller,[AI_trap])).

Lemma split_types vs a b :
  map typeof vs = a ++ b ->
  exists left right, vs = left ++ right /\ map typeof left = a /\ map typeof right = b.
Proof.
  revert vs. induction a as [|t a ih]; intros vs hit.
  - now exists [],vs.
  - destruct vs as [|v vs]; [discriminate|]. injection hit as eq more.
    destruct (ih _ more) as (u & w & -> & same & typed).
    exists (v::u),w. cbn [map]. now rewrite eq,same.
Qed.

Lemma split_tokens xs a b :
  Forall2 encoded xs (a ++ b) ->
  exists left right, xs = left ++ right /\ Forall2 encoded left a /\ Forall2 encoded right b.
Proof.
  revert xs. induction a as [|i a ih]; intros xs pairs.
  - exists [],xs. split; [reflexivity|]. split; [constructor|assumption].
  - inversion pairs as [|x y us vs hit more]; subst.
    destruct (ih _ more) as (u & v & -> & l & r).
    exists (x::u),v. split; [reflexivity|]. split; [constructor|]; assumption.
Qed.

Lemma composition C xs ys a b c :
  simulates C xs (Tf a b) -> simulates C ys (Tf b c) ->
  simulates C (xs ++ ys) (Tf a c).
Proof.
  intros first second tokens pairs env ref vs same typed below tail.
  destruct (split_tokens _ _ _ pairs) as (left & right & -> & p & q).
  rewrite existsb_app.
  destruct (first _ p _ _ _ same typed below tail) as
    [(mid & next & us & matched & owner & types & one & steps)|(may & faulted & trapped)].
  - destruct (second _ q _ _ _ matched types below tail) as
      [(final & after & values & ok & kept & result & two & more)|(may & [cost stop] & trapped)].
    + left. exists final,after,values. split; [assumption|]. split; [congruence|].
      split; [assumption|]. split; [eapply append_moves; eassumption|].
      intros. unfold MemoryExecution.surround. rewrite <- app_assoc.
      eapply rt_trans; [exact (steps _ _ _ _ (ys ++ rest))|apply more].
    + right. rewrite may, Bool.orb_true_r. split; [reflexivity|]. split.
      * exists (length left + cost). eapply fault_after; eassumption.
      * intros. unfold MemoryExecution.surround. rewrite <- app_assoc.
        eapply rt_trans; [exact (steps _ _ _ _ (ys ++ rest))|apply trapped].
  - right. rewrite may. split; [reflexivity|]. split.
    + destruct faulted as [cost stop]. exists cost. now apply fault_later.
    + intros. unfold MemoryExecution.surround. rewrite <- app_assoc. apply trapped.
Qed.

Lemma weakening C code a b ts :
  simulates C code (Tf a b) -> simulates C code (Tf (ts ++ a) (ts ++ b)).
Proof.
  intros run tokens pairs env ref vs same typed below tail.
  destruct (split_types _ _ _ typed) as (extra & us & -> & prefix & types).
  destruct (run _ pairs _ _ _ same types (below ++ extra) tail) as
    [(final & after & values & ok & kept & result & steps & more)|stop].
  2: { right. now rewrite !app_assoc. }
  left. exists final,after,(extra ++ values). rewrite map_app, prefix, result, !app_assoc.
  auto 8.
Qed.

Definition fixed i :=
  match i with
  | BI_unreachable => Some (0,None)
  | BI_nop => Some (1,None)
  | BI_drop => Some (26,None)
  | BI_select => Some (27,None)
  | BI_get_local i => Some (32,Some i)
  | BI_set_local i => Some (33,Some i)
  | BI_tee_local i => Some (34,Some i)
  | _ => None
  end.

Lemma fixed_opcode op bs i :
  instruction op bs i ->
  match fixed i with
  | Some (k,None) => op = k /\ bs = []
  | Some (k,Some j) => op = k /\ field_at bs j []
  | None => True
  end.
Proof.
  intros ins. destruct ins; try exact I; try (now split).
  - lazymatch goal with r : row _ _ _ _ |- _ =>
      cbn [row seq combine In] in r;
      destruct r as [e|[e|[e|[e|[e|[]]]]]]; inversion e; subst; try exact I;
      (split; [reflexivity|assumption])
    end.
  - lazymatch goal with r : access_at _ _ |- _ =>
      pose proof (in_combine_r _ _ _ _ r) as possible;
      cbn [StackTyping.accesses In] in possible;
      repeat destruct possible as [<-|possible]; first [exact I|contradiction]
    end.
  - lazymatch goal with r : FunctionBridge.numeric _ _ |- _ =>
      pose proof (in_combine_r _ _ _ _ r) as possible;
      assert (all : forallb (fun item => match item with
        | Some i => match fixed i with Some _ => false | None => true end
        | None => false end) StackTyping.instructions = true) by reflexivity;
      apply forallb_forall with (x:=Some i) in all; [|exact possible];
      cbn beta iota in all; destruct (fixed i) as [[k index]|]; [discriminate|exact I]
    end.
Qed.

Lemma single_token ts i : Forall2 encoded ts [i] ->
  exists op bs, ts = [(op,bytes bs)] /\ instruction op bs i.
Proof.
  intros pairs. inversion pairs as [|x y xs ys [op [bs [hit inst]]] more]; subst.
  inversion more; subst. now exists op,bs.
Qed.

Lemma local_slot C env ref i t :
  agrees C env ref -> nth_error (tc_local C) i = Some t ->
  exists old, nth_error (f_locs ref) i = Some old /\ typeof old = t.
Proof.
  intros [types _]. rewrite <- types, nth_error_map. destruct (nth_error _ _); [|discriminate].
  intros [= <-]. eauto.
Qed.

Local Ltac start_single :=
  intros tokens pairs env ref vs same typed below tail;
  destruct (single_token _ _ pairs) as (op & bs & -> & ins).

Local Ltac unchanged_frame values :=
  match goal with same : agrees _ ?env ?ref |- _ =>
  left; exists env,ref,values; split; [exact same|]; split; [reflexivity|];
  split; [cbn [map]; congruence|]; rewrite ?app_nil_r; split end.

Lemma simulate_const C v : simulates C [BI_const v] (Tf [] [typeof v]).
Proof.
  start_single. apply map_eq_nil in typed. subst vs.
  unchanged_frame [v].
  - rewrite ControlTargets.words_app. rewrite <- app_assoc.
    econstructor; [|exact (FrameSteps.push_constant _ _ _ _ _ _ _ ins)|constructor].
    destruct (FrameSteps.immediate _ _ _ ins) as [[lo hi] _].
    apply Bool.orb_true_iff. left. unfold FrameSteps.pure. apply Bool.orb_true_iff. right.
    apply Bool.andb_true_iff. split; apply Nat.leb_le; lia.
  - intros w caller n ls rest. unfold MemoryExecution.surround. rewrite map_app, <- app_assoc. apply rt_refl.
Qed.

Lemma simulate_nop C : simulates C [BI_nop] (Tf [] []).
Proof.
  start_single. apply map_eq_nil in typed. subst vs.
  destruct (fixed_opcode _ _ _ ins) as [-> ->]. unchanged_frame (@nil datatypes.value).
  - econstructor; [reflexivity|reflexivity|constructor].
  - intros. apply single_step, r_simple, rs_nop.
Qed.

Lemma simulate_drop C t : simulates C [BI_drop] (Tf [t] []).
Proof.
  start_single. destruct vs as [|v [|u vs]]; try discriminate.
  destruct (fixed_opcode _ _ _ ins) as [-> ->]. unchanged_frame (@nil datatypes.value).
  - rewrite ControlTargets.words_app, <- app_assoc.
    econstructor; [reflexivity|reflexivity|constructor].
  - intros w caller n ls rest. unfold MemoryExecution.surround. rewrite map_app, <- app_assoc.
    apply (single_step _ _ _ _ _ _ _ below rest [BI_const v;BI_drop] []), r_simple, rs_drop.
Qed.

Lemma simulate_select C t : simulates C [BI_select] (Tf [t;t;T_i32] [t]).
Proof.
  start_single. destruct vs as [|x [|y [|c [|extra vs]]]]; try discriminate.
  destruct c as [c| | |]; try discriminate. injection typed as a b.
  destruct (fixed_opcode _ _ _ ins) as [-> ->].
  left. exists env,ref,[if condition c then x else y]. split; [exact same|].
  split; [reflexivity|]. split; [destruct (condition c); cbn [map]; congruence|]. split.
  - rewrite !ControlTargets.words_app, <- !app_assoc.
    econstructor; [reflexivity| |constructor].
    apply (proj1 (FrameSteps.select_step NumericSteps.unary NumericSteps.binary_value
      x y c (words below ++ tail) env ltac:(congruence))).
  - intros w caller n ls rest. unfold MemoryExecution.surround. rewrite !map_app, <- !app_assoc.
    apply control_step. apply (choose _ _ below rest x y c). congruence.
Qed.

Lemma simulate_get C i t :
  nth_error (tc_local C) i = Some t ->
  simulates C [BI_get_local i] (Tf [] [t]).
Proof.
  intros slot. start_single. apply map_eq_nil in typed. subst vs.
  destruct (local_slot _ _ _ _ _ same slot) as (v & found & ty).
  destruct (fixed_opcode _ _ _ ins) as [-> index]. unchanged_frame [v].
  - rewrite ControlTargets.words_app, <- app_assoc.
    econstructor; [reflexivity| |constructor].
    destruct same as [_ (sparse & args & reflects & rep)].
    unfold NumericSteps.step, FrameSteps.move, FrameSteps.access.
    rewrite (proj1 (ControlTargets.decoded _ _ _ index)), reflects, (rep _ _ found). reflexivity.
  - intros w caller n ls rest. unfold MemoryExecution.surround. rewrite map_app, <- app_assoc.
    apply (single_step _ _ _ _ _ _ _ below rest [BI_get_local i] [BI_const v]).
    now apply r_get_local.
Qed.

Lemma simulate_write C i t (tee : bool) :
  nth_error (tc_local C) i = Some t ->
  simulates C [if tee then BI_tee_local i else BI_set_local i] (Tf [t] (if tee then [t] else [])).
Proof.
  intros slot. start_single. destruct vs as [|v [|extra vs]]; try discriminate.
  injection typed as ty.
  destruct (local_slot _ _ _ _ _ same slot) as (old & found & old_ty).
  assert (equal : typeof v = typeof old) by congruence.
  assert (field : field_at bs i []) by
    (destruct tee; exact (proj2 (fixed_opcode _ _ _ ins))).
  destruct same as [types (sparse & args & reflects & rep)].
  destruct (LocalValues.assign_step _ _ _ below _ _ _ _ _ tee rep field found equal)
    as [_ [rep' reduce]].
  left. exists (FrameSteps.assign env i (word v)),(set_local ref i v),(if tee then [v] else []).
  split.
  { split; [now rewrite (proj1 (proj2 (local_slots _ _ _ _ found equal)))|].
    exists (LocalValues.local_write sparse i (word v)),args. split; [now apply FrameSteps.writes|exact rep']. }
  split; [reflexivity|]. split; [destruct tee; cbn [map]; congruence|]. split.
  - pose proof (proj1 (ControlTargets.decoded _ _ _ field)) as index.
    destruct tee; destruct (fixed_opcode _ _ _ ins) as [-> _];
      rewrite ?app_nil_r, !ControlTargets.words_app, <- !app_assoc;
      (econstructor; [reflexivity|unfold NumericSteps.step, FrameSteps.move; rewrite index; reflexivity|constructor]).
  - intros w caller n ls rest. specialize (reduce w caller n ls rest).
    unfold MemoryExecution.surround. rewrite map_app, <- app_assoc.
    destruct tee; [exact reduce|now rewrite app_nil_r].
Qed.

Lemma simulate_unreachable C ps rs : simulates C [BI_unreachable] (Tf ps rs).
Proof.
  start_single. destruct (fixed_opcode _ _ _ ins) as [-> ->]. right.
  split; [reflexivity|]. split.
  - exists 1,[],(0,[]),[],(words (below ++ vs) ++ tail),env.
    split; [reflexivity|]. split; [reflexivity|]. split; [constructor|].
    intros all m f callers s [hit (bodies & body & impl & lookup & fetch)] _ _.
    unfold step_once. now rewrite hit,impl,lookup,fetch.
  - intros. apply FunctionExecution.lift_trap. apply rt_step. unfold reduce_tuple.
    apply r_simple, rs_unreachable.
Qed.

Lemma simulate_numeric C i ps t :
  NumericExecution.numeric_kind i = true -> NumericExecution.checked i ps t ->
  simulates C [i] (Tf ps [t]).
Proof.
  intros kind supported. start_single.
  destruct (NumericExecution.execute _ _ _ _ _ _ ins kind supported typed)
    as [row [(v & ty & step & reduction)|(may & step & reduction)]].
  - unchanged_frame [v].
    + rewrite !ControlTargets.words_app, <- !app_assoc.
      econstructor; [exact (numeric_pure _ _ row)|apply step|constructor].
    + intros w caller n ls rest. unfold MemoryExecution.surround.
      rewrite !map_app, <- !app_assoc.
      rewrite (app_assoc (map BI_const vs) [i] rest).
      apply (single_step _ _ _ _ _ _ _ below rest (map BI_const vs ++ [i]) [BI_const v]).
      apply r_simple. exact (MemoryExecution.numeric_step _ _ reduction).
  - right. split; [cbn [existsb]; now rewrite may|]. split.
    + exists 1,[],(op,bytes bs),[],(words (below ++ vs) ++ tail),env.
      split; [reflexivity|]. split; [reflexivity|]. split; [constructor|].
      intros all m f callers s hit stack local.
      rewrite (operand_step _ _ _ _ _ _ _ hit (numeric_pure _ _ row)), stack, local,
        ControlTargets.words_app, <- app_assoc, step. reflexivity.
    + intros w caller n ls rest. unfold MemoryExecution.surround.
      rewrite map_app, <- !app_assoc, (app_assoc (map BI_const vs) [i] rest).
      apply (FunctionExecution.lift_trap caller n ls below rest _ _ (map BI_const vs ++ [i])).
      apply rt_step. unfold reduce_tuple. apply r_simple. exact (MemoryExecution.numeric_step _ _ reduction).
Qed.

Definition straight_line i :=
  match i with
  | BI_unreachable | BI_const _ | BI_drop | BI_nop | BI_select
  | BI_get_local _ | BI_set_local _ | BI_tee_local _ => true
  | _ => NumericExecution.selected i
  end.

Theorem typed_moves C code tf :
  be_typing C code tf -> forallb straight_line code = true -> simulates C code tf.
Proof.
  intros types. induction types; intros local; try discriminate.
  - apply simulate_const.
  - apply simulate_numeric; [reflexivity|]. apply NumericExecution.always, NumericExecution.unary_total; [assumption|].
    exact (proj1 (proj1 (Bool.andb_true_iff _ _) local)).
  - apply simulate_numeric; [reflexivity|]. apply NumericExecution.binary_checked; [assumption|].
    exact (proj1 (proj1 (Bool.andb_true_iff _ _) local)).
  - apply simulate_numeric; [reflexivity|now apply NumericExecution.always, NumericExecution.test_total].
  - apply simulate_numeric; [reflexivity|now apply NumericExecution.always, NumericExecution.compare_total].
  - destruct sx; [|discriminate]. apply simulate_numeric; [reflexivity|].
    apply NumericExecution.conversion_checked; [assumption|].
    exact (proj1 (proj1 (Bool.andb_true_iff _ _) local)).
  - apply simulate_numeric; [reflexivity|now apply NumericExecution.always, NumericExecution.reinterpret_total].
  - apply simulate_unreachable.
  - apply simulate_nop.
  - apply simulate_drop.
  - apply simulate_select.
  - now apply simulate_get.
  - exact (simulate_write _ _ _ false H0).
  - exact (simulate_write _ _ _ true H0).
  - intros tokens pairs env ref vs same typed below tail.
    inversion pairs; subst. apply map_eq_nil in typed. subst vs.
    left. exists env,ref,[]. split; [assumption|]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor|intros; apply rt_refl].
  - rewrite forallb_app, Bool.andb_true_iff in local. eapply composition; [apply IHtypes1|apply IHtypes2]; tauto.
  - now apply weakening, IHtypes.
Qed.

Lemma linear_encoding tree code :
  corresponds tree code -> forallb straight_line code = true -> Forall2 encoded (emit tree []) code.
Proof.
  intros corr. induction corr; intros local.
  - constructor.
  - cbn [forallb] in local. apply Bool.andb_true_iff in local as [_ rest_ok].
    constructor; [now exists op,bs|now apply IHcorr].
  - destruct H as [->|[->| ->]]; discriminate.
  - discriminate.
Qed.

Lemma end_step all m f body callers s :
  current all m f body -> skipn (pc f) (snd body) = [] ->
  step_once all f callers s = MeteredCalls.leave (operands f) callers s.
Proof.
  intros [here (bodies & wasm & found)] at_end.
  assert (last : nth_error (snd body) (pc f) = None).
  { apply nth_error_None. apply (f_equal (@length token)) in at_end.
    rewrite skipn_length in at_end. cbn [length] in at_end. lia. }
  unfold step_once. now rewrite here, wasm, found, last.
Qed.

Definition returned s result :=
  match result with
  | Some vs => Ok (s,nth_error (words vs) 0)
  | None => Err (Trap,s)
  end.
Definition outcome_at s vs cost fuel :=
  if Nat.ltb fuel cost then (Err (Exhausted,s),0)
  else (returned s vs,fuel-cost).

Lemma run_moves all m body s f vs final :
  current all m f body -> pc f = 0 ->
  moves (snd body) (operands f) (locals f) (words vs) final ->
  forall fuel, evaluate fuel all f [] s = outcome_at s (Some vs) (S (length (snd body))) fuel.
Proof.
  intros loaded initial steps fuel.
  assert (pos : skipn (pc f) (snd body) = snd body ++ []) by now rewrite initial, app_nil_r.
  destruct (fetched_moves all m body [] s _ _ _ _ _ steps f [] loaded pos eq_refl eq_refl)
    as [cut (g & run & current_g & last & values & _)].
  unfold outcome_at. destruct (Nat.ltb _ _) eqn:lt.
  - apply Nat.ltb_lt in lt. apply cut. lia.
  - apply Nat.ltb_ge in lt. set (extra := fuel - S (length (snd body))).
    replace fuel with (length (snd body) + S extra) at 1 by (unfold extra; lia).
    rewrite (resume_prefix _ _ _ _ _ _ _ _ run). cbn [evaluate].
    rewrite (end_step _ _ _ _ _ _ current_g last), values. reflexivity.
Qed.

Lemma run_fault all m body s f cost :
  current all m f body -> pc f = 0 ->
  interrupted (snd body) (operands f) (locals f) cost ->
  forall fuel, evaluate fuel all f [] s = outcome_at s None cost fuel.
Proof.
  intros loaded initial (before & item & later & ys & mid & split & -> & steps & stop) fuel.
  assert (pos : skipn (pc f) (snd body) = before ++ item :: later) by now rewrite initial.
  destruct (fetched_moves all m body [] s _ _ _ _ _ steps f (item :: later) loaded pos eq_refl eq_refl)
    as [cut (g & run & current_g & last & stack & local & _)].
  unfold outcome_at. destruct (Nat.ltb _ _) eqn:lt.
  - apply Nat.ltb_lt in lt. apply cut. lia.
  - apply Nat.ltb_ge in lt. set (extra := fuel - S (length before)).
    replace fuel with (length before + S extra) at 1 by (unfold extra; lia).
    rewrite (resume_prefix _ _ _ _ _ _ _ _ run). cbn [evaluate].
    rewrite (stop all m g [] s (at_cursor _ _ _ _ _ _ current_g last) stack local). reflexivity.
Qed.

Definition metered s values cost (budget : fuel) available :=
  (fst (outcome_at s values cost available),
   billed (fst budget) (snd budget) (Nat.min available cost)).

Lemma exact_charge s values cost n limit spent :
  let out := outcome_at s values cost n in
  let used := spent + (n - snd out) in
  (fst out, (limit,cond (ltb used (2 ^ 64)) used (2 ^ 64 - 1))) =
  metered s values cost (limit,spent) n.
Proof.
  intros out used. unfold metered. cbn [fst snd]. unfold used.
  rewrite (bill limit spent (n - snd out)).
  assert (n - snd out = Nat.min n cost).
  { unfold out, outcome_at. destruct (Nat.ltb n cost) eqn:lt; cbn [snd].
    - apply Nat.ltb_lt in lt. lia.
    - apply Nat.ltb_ge in lt. lia. }
  now rewrite H.
Qed.

Definition outcome code rs result cost :=
  match result with
  | Some vs => map typeof vs = rs /\ cost = S (length code)
  | None => existsb NumericExecution.can_trap code = true /\ 1 <= cost <= length code
  end.

(* The post-state, result values and execution path are conclusions.
   The same result works for every budget, including zero and exactly
   enough fuel to run the body but not the final return. *)
Theorem invoke all m addr id args rs groups tree instrs owner C :
  nth_error all (fst addr) = Some m ->
  entry_body m (snd addr) id (map typeof args) rs groups tree ->
  corresponds tree instrs ->
  let ts := TypingBridge.Indexed.flatten_groups groups in
  instantiation_spec.module_func_typing C
    (Build_module_func (Mk_typeidx id) ts instrs) (Tf (map typeof args) rs) ->
  forallb straight_line instrs = true ->
  exists result cost, outcome instrs rs result cost /\
    (forall s budget,
      run all addr (map word args) s budget =
      metered s result cost budget (allowance m addr budget)) /\
    (forall (w : store_record) a caller,
      nth_error (s_funcs w) a = Some (FC_func_native owner (Tf (map typeof args) rs) ts instrs) ->
      reduce_trans (host_instance:=host_instance)
        (tt,w,caller,seq.cat (v_to_e_list args) [AI_invoke a])
        (tt,w,caller,FunctionExecution.result_code result)).
Proof.
  intros here body corr ts [_ [_ typed]] restricted.
  pose proof (start_call _ _ _ _ _ _ _ _ _ owner here body corr) as
    [_ [entry entered]].
  set (f := start addr (map word args) (result_tags rs)).
  set (ref := Build_frame (seq.cat args (n_zeros ts)) owner).
  set (ctx := FunctionTyping.function_context C (map typeof args) ts rs).
  assert (locals_ok : agrees ctx (locals f) ref).
  { split; [|exists [],(map word args); split; [apply FrameSteps.initial|apply LocalValues.initial_frame]].
    change (map typeof (args ++ n_zeros ts) = map typeof args ++ ts).
    rewrite map_app. f_equal. apply type_preservation.n_zeros_typing. }
  change (be_typing ctx instrs (Tf [] rs)) in typed.
  assert (loaded : current all m f (CodeSection.render groups tree)).
  { split; [exact here|exact (proj2 (proj2 body))]. }
  pose proof (linear_encoding _ _ corr restricted) as encoded_body.
  pose proof (ModuleValidation.paired_length _ _ _ encoded_body) as count.
  destruct (typed_moves _ _ _ typed restricted _ encoded_body _ _ [] locals_ok eq_refl [] [])
    as [(final & after & values & ok & kept & results & steps & reduced)|(may & [cost stop] & reduced)].
  - cbn [app] in steps. rewrite !app_nil_r in steps.
    exists (Some values),(S (length (emit tree []))). split; [split; congruence|]. split.
    + intros s [limit spent]. rewrite (proj1 (entry s (limit,spent))). unfold expected.
      rewrite (run_moves _ _ _ s f values final loaded eq_refl steps).
      apply exact_charge.
    + intros w a caller lookup. eapply rt_trans; [exact (entered w a caller lookup)|].
      specialize (reduced w caller (length rs) [] []).
      unfold MemoryExecution.surround in reduced. cbn [app map] in reduced.
      rewrite !app_nil_r in reduced.
      eapply rt_trans; [exact reduced|].
      rewrite <- results, map_length. apply FunctionExecution.finish_body.
  - exists None,cost. split.
    { split; [exact may|]. destruct stop as (before & item & later & ys & mid & eq & -> & _).
      rewrite eq,app_length in count. cbn [length] in count. lia. }
    split.
    + intros s [limit spent]. rewrite (proj1 (entry s (limit,spent))). unfold expected.
      rewrite (run_fault _ _ _ s f cost loaded eq_refl stop). apply exact_charge.
    + intros w a caller lookup. eapply rt_trans; [exact (entered w a caller lookup)|].
      specialize (reduced w caller (length rs) [] []).
      unfold MemoryExecution.surround in reduced. cbn [app map] in reduced.
      now rewrite app_nil_r in reduced.
Qed.

Lemma function_at source extra tfs fs gs es ds ins outs i id ps rs ts instrs :
  instantiation_spec.module_typing (ModuleValidation.build source tfs fs gs es ds extra) ins outs ->
  nth_error tfs id = Some (Tf ps rs) ->
  nth_error fs i = Some (Build_module_func (Mk_typeidx id) ts instrs) ->
  exists C, instantiation_spec.module_func_typing C
    (Build_module_func (Mk_typeidx id) ts instrs) (Tf ps rs).
Proof.
  intros (fts & gts & functions & rest) sig found.
  destruct (paired _ _ _ _ _ functions found) as ([params results] & _ & typed).
  destruct typed as [bound [same body]].
  cbn [tc_types_t] in same. rewrite (nth_error_nth _ _ _ sig) in same.
  pose proof (ssrbool.elimT eqtype.eqP same) as equal. injection equal as <- <-.
  eexists. split; [exact bound|]. split; [|exact body].
  cbn [tc_types_t]. now rewrite (nth_error_nth _ _ _ sig).
Qed.

(* From bytes to a return or trap and the exact bill for every
   straight-line function in this fragment. The WasmCert closure must
   be installed at the address used by its invocation. *)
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
    (valid = true -> forallb straight_line instrs = true ->
     forall all j args owner,
       nth_error all j = Some m -> map typeof args = ps ->
       exists result cost, outcome instrs rs result cost /\
         (forall s budget, run all (j,i) (map word args) s budget =
            metered s result cost budget (allowance m (j,i) budget)) /\
         (forall (w : store_record) a caller,
           nth_error (s_funcs w) a = Some (FC_func_native owner (Tf ps rs) ts instrs) ->
           reduce_trans (host_instance:=host_instance)
             (tt,w,caller,seq.cat (v_to_e_list args) [AI_invoke a])
             (tt,w,caller,FunctionExecution.result_code result))).
Proof.
  intros decoded hit m.
  destruct (decoded_entry _ _ _ name bindings _ _ _ decoded hit) as
    (tfs & fs & gs & es & ds & fts & defs & ps & rs & groups & tree & instrs &
      checked & same & typed & _ & found & corr & body).
  exists tfs,fs,gs,es,ds,fts,defs,ps,rs,groups,tree,instrs.
  do 5 (split; [assumption|]).
  intros valid restricted all j args owner installed <-.
  destruct (proj1 checked valid) as (ins & outs & module_ok).
  destruct (function_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ module_ok typed found) as [C legal].
  exact (invoke all m (j,i) id args rs groups tree instrs owner C installed body corr legal restricted).
Qed.

Print Assumptions typed_moves.
Print Assumptions from_bytes.
