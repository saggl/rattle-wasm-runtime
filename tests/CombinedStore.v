(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia ZArith Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import HostExecution ControlExecution.
From Proof Require MixedExecution HostHistory Reference MemoryExecution FunctionExecution.
Import ListNotations.
Module E := interpreter_func.EmptyHost.
Module M := MixedExecution.
Module H := HostHistory.

(* EmptyHost has no host closures. Embed the native closures at their
   original addresses and give the installed byte functions fresh ones. *)
Definition native (cl : E.function_closure) : datatypes.function_closure (option (list nat)) :=
  match cl with
  | FC_func_native owner tf ts code => FC_func_native owner tf ts code
  | FC_func_host _ impossible => match impossible with end
  end.

Section Combined.
Variable all : list MeteredCalls.instance.

Definition attach (w : E.store_record) : wasm_store :=
  Build_store_record (map native (s_funcs w) ++ s_funcs (M.registry all))
    (s_tables w) (s_mems w) (s_globals w).

Lemma guest w a cl : nth_error (s_funcs w) a = Some cl ->
  nth_error (s_funcs (attach w)) a = Some (native cl).
Proof.
  intros hit. cbn [attach s_funcs]. rewrite nth_error_app1, nth_error_map. exact (f_equal (option_map native) hit).
  rewrite map_length. apply nth_error_Some. intros bad. discriminate (eq_trans (eq_sym bad) hit).
Qed.

Definition offset (w : E.store_record) a := length (s_funcs w) + a.

Lemma installed w a cl : nth_error (s_funcs (M.registry all)) a = Some cl ->
  nth_error (s_funcs (attach w)) (offset w a) = Some cl.
Proof.
  unfold offset. cbn [attach s_funcs].
  rewrite nth_error_app2 by (rewrite map_length; apply Nat.le_add_r). rewrite map_length.
  now rewrite Nat.add_comm,Nat.add_sub.
Qed.

Lemma global w i j v u :
  supdate_glob w i j v = Some u ->
  supdate_glob (attach w) i j v = Some (attach u).
Proof.
  unfold supdate_glob,sglob_ind,supdate_glob_s,option_bind.
  destruct (nth_error (inst_globs i) j) as [k|]; [|discriminate].
  cbn [attach s_globals]. destruct (nth_error (s_globals w) k); [now intros [= <-]|discriminate].
Qed.

Local Notation plain := (reduce (host_instance:=E.host_instance)).
Local Notation mixed := (reduce (host_instance:=byte_host)).

(* Every WasmCert reduction, including a nested reduction, transports
   unchanged. The byte channel may be in any state before the step. *)
Theorem transport c hs w f es hs' u g rest :
  plain hs w f es hs' u g rest ->
  mixed c (attach w) f es c (attach u) g rest.
Proof.
  intros step. induction step.
  - now apply r_simple.
  - now apply r_call.
  - eapply r_call_indirect_success; [exact H|exact (guest _ _ _ H0)|].
    destruct cl as [|? []]. exact H1.
  - eapply r_call_indirect_failure1; [exact H|exact (guest _ _ _ H0)|].
    destruct cl as [|? []]. exact H1.
  - now apply r_call_indirect_failure2.
  - subst cl. eapply r_invoke_native with (ts:=ts) (k:=k) (t1s:=t1s) (n:=n);
      try eassumption; [exact (guest _ _ _ H)|reflexivity].
  - destruct h.
  - destruct h.
  - now apply r_get_local.
  - eapply r_set_local; eassumption.
  - now apply r_get_global.
  - apply r_set_global. now apply global.
  - eapply r_load_success; eassumption.
  - eapply r_load_failure; eassumption.
  - eapply r_load_packed_success; eassumption.
  - eapply r_load_packed_failure; eassumption.
  - eapply r_store_success with (i:=i) (mem':=mem') (s:=attach s); eassumption.
  - eapply r_store_failure; eassumption.
  - eapply r_store_packed_success with (i:=i) (mem':=mem') (s:=attach s); eassumption.
  - eapply r_store_packed_failure; eassumption.
  - eapply r_current_memory; eassumption.
  - eapply r_grow_memory_success with (i:=i) (mem':=mem') (s:=attach s); eassumption.
  - eapply r_grow_memory_failure; eassumption.
  - eapply r_label; eassumption.
  - now apply r_local.
Qed.

Definition relocate w (event : H.event) := (offset w (fst event),snd event).

(* The host never touches the guest's closures, tables, memory or globals.
   Even the first trap, full channel or oversized argument is retained. *)
Theorem replay w c log final :
  H.replay (M.registry all) c log final ->
  H.replay (attach w) c (map (relocate w) log) final.
Proof.
  intros run. induction run as
    [c|c a h i r mid rest final hit call _ last next ih|a x cap data hit byte full|c a h x hit large].
  - constructor.
  - pose proof (installed w _ _ hit) as found.
    assert (apply_host c (attach w) (signature h) h [VAL_int32 i] mid (Some (attach w,r))) as applied.
    { inversion call; subst; constructor; assumption. }
    eapply H.invoke; [exact found|exact applied| |intros trap; now rewrite (last trap)|exact ih].
    intros f. destruct h;
      (eapply r_invoke_host_success with (vcs:=[VAL_int32 i]) (n:=1)
        (ves:=v_to_e_list [VAL_int32 i]);
        [exact found|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact applied]).
  - apply H.full; [now apply installed|assumption|assumption].
  - eapply H.oversized; [exact (installed _ _ _ hit)|assumption].
Qed.

Local Notation config := (unit * E.store_record * frame * list administrative_instruction)%type.
Local Notation combined := (channel * wasm_store * frame * list administrative_instruction)%type.
Local Notation reduces := (reduce_trans (host_instance:=byte_host)).
Definition project (c : channel) (x : config) : combined :=
  let '(_,w,f,es) := x in (c,attach w,f,es).

Theorem steps c x y :
  reduce_trans (host_instance:=E.host_instance) x y ->
  reduces (project c x) (project c y).
Proof.
  intros path. induction path as [x y step|x|x y z _ first _ last].
  - destruct x as [[[hs w] f] es],y as [[[hs' u] g] rest].
    apply rt_step. exact (transport c _ _ _ _ _ _ _ _ step).
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Definition suspend (caller : frame) n ls below rest (x : combined) :=
  let '(c,w,f,es) := x in
  (c,w,caller,[AI_local n f [AI_label n [] (wrap ls (lfill (LH_base below (to_e_list rest)) es))]]).

Lemma lift_labels c w f es d u g rest ls :
  mixed c w f es d u g rest -> mixed c w f (wrap ls es) d u g (wrap ls rest).
Proof.
  revert es rest. induction ls as [|l outer ih]; [auto|].
  intros es rest step. apply ih.
  eapply r_label with (lh:=LH_rec (pending l) (arity l) (to_e_list (continuation l))
    (LH_base [] []) (to_e_list (suffix l))); [exact step| |];
    unfold around; cbn [lfill]; rewrite !seq.cats0; reflexivity.
Qed.

Lemma lift_step caller n ls below rest x y :
  reduce_tuple (host_instance:=byte_host) x y ->
  reduce_tuple (host_instance:=byte_host) (suspend caller n ls below rest x)
    (suspend caller n ls below rest y).
Proof.
  destruct x as [[[c w] f] es], y as [[[d u] g] code]. intros step.
  cbn [suspend reduce_tuple]. apply r_local.
  eapply r_label with (lh:=LH_rec [] n [] (LH_base [] []) [])
    (es:=wrap ls (lfill (LH_base below (to_e_list rest)) es))
    (es':=wrap ls (lfill (LH_base below (to_e_list rest)) code));
    [apply lift_labels| |]; try (cbn [lfill]; rewrite !seq.cats0; reflexivity).
  eapply r_label with (lh:=LH_base below (to_e_list rest)); [exact step|reflexivity|reflexivity].
Qed.

(* Carry only the Core rules that differ from the pinned WasmCert.
   A signed load must get its unextended bytes from the same mixed store.
   The original reference path still determines which rule is used. *)
Definition site c w caller f n ls below code rest : combined :=
  (c,w,caller,[AI_local n f [AI_label n []
    (wrap ls (to_e_list (MemoryExecution.surround below code rest)))]]).

Inductive correction : combined -> combined -> Prop :=
| numeric c w caller f n ls below args i rest out :
    CoreNumbers.calculation i args out ->
    correction (site c w caller f n ls (below ++ args) [i] rest)
      (match out with
       | Some v => site c w caller f n ls (below ++ [v]) [] rest
       | None => (c,w,caller,[AI_trap])
       end)
| extend c w caller f n ls below k t tp align off rest raw x :
    let i := BI_load t (Some (tp,SX_S)) align off in
    mixed c w f [AI_basic (BI_const (VAL_int32 k)); AI_basic i]
      c w f [AI_basic (BI_const raw)] ->
    Z.of_nat x = MemoryLoads.core_load (tp_length tp) (8 * t_length t) true (GlobalValues.word raw) ->
    correction (site c w caller f n ls (below ++ [VAL_int32 k]) [i] rest)
      (site c w caller f n ls (below ++ [MemoryLoads.of_word t x]) [] rest)
| nested caller n ls below rest x y :
    correction x y ->
    correction (suspend caller n ls below rest x) (suspend caller n ls below rest y).

Definition action core (x y : combined) :=
  reduce_tuple (host_instance:=byte_host) x y \/ (core = true /\ correction x y).
Definition path core := clos_refl_trans _ (action core).

Definition positive core x y := exists z, action core x z /\ path core z y.

Lemma first core x y : path core x y -> x = y \/ positive core x y.
Proof.
  induction 1 as [x y step|x|x y z _ [->|(mid & step & more)] rest last].
  - right. exists y. split; [assumption|apply rt_refl].
  - now left.
  - exact last.
  - right. exists mid. split; [assumption|]. eapply rt_trans; eassumption.
Qed.

Lemma through core x y z final :
  path core x y -> action core y z -> path core z final -> positive core x final.
Proof.
  intros prefix step suffix. destruct (first _ _ _ prefix) as [->|(mid & move & more)].
  - now exists z.
  - exists mid. split; [exact move|]. eapply rt_trans; [exact more|].
    eapply rt_trans; [apply rt_step; exact step|exact suffix].
Qed.

(* Each constructor requires one reduction, including a Core correction
   when enabled. A reflexive path alone cannot produce a stream. *)
CoInductive diverges core : combined -> Prop :=
| running x y : action core x y -> diverges core y -> diverges core x.

Lemma ordinary core x y : reduces x y -> path core x y.
Proof.
  intros run. induction run; [apply rt_step; now left|apply rt_refl|eapply rt_trans; eassumption].
Qed.

Lemma pinned x y : path false x y -> reduces x y.
Proof.
  intros run. induction run; [apply rt_step; destruct H as [h|[bad _]]; congruence|
    apply rt_refl|eapply rt_trans; eassumption].
Qed.

Lemma lift core caller n ls below rest x y :
  path core x y -> path core (suspend caller n ls below rest x) (suspend caller n ls below rest y).
Proof.
  intros run. induction run as [x y step|x|x y z _ left _ right]; [apply rt_step|apply rt_refl|eapply rt_trans; eassumption].
  destruct step as [old|[enabled new]].
  - left. now apply lift_step.
  - right. split; [assumption|now apply nested].
Qed.

Lemma suspend_project c caller n ls below rest x :
  project c (FunctionExecution.suspended caller n ls below rest x) =
    suspend caller n ls below rest (project c x).
Proof. now destruct x as [[[hs w] f] es]. Qed.

Theorem execution core c x y :
  Reference.path core x y -> path core (project c x) (project c y).
Proof.
  intros run. induction run as [x y one|x|x y z _ left _ right]; [|apply rt_refl|eapply rt_trans; eassumption].
  induction one.
  - apply ordinary,steps,H0.
  - apply ordinary,steps,H0.
  - apply ordinary,steps. now apply control_step.
  - apply ordinary,steps. now apply branch_step.
  - apply ordinary,steps,branch_exit.
  - apply ordinary,steps,explicit_return.
  - apply ordinary,steps,FunctionExecution.finish_body.
  - apply ordinary,steps,unwind.
  - apply ordinary,steps. now apply Instantiation.enter_function.
  - apply ordinary,steps. eapply Reference.dispatch_step; eassumption.
  - apply ordinary,steps. now apply Reference.dispatch_trap.
  - rewrite !suspend_project. now apply lift.
  - apply rt_step. right. split; [assumption|].
    pose proof (numeric c (attach s) caller f n ls below args i rest out H0) as checked.
    destruct out; exact checked.
  - apply rt_step. right. split; [assumption|].
    eapply extend; [exact (transport c _ _ _ _ _ _ _ _ H0)|assumption].
  - apply ordinary,steps. unfold MemoryExecution.surround. rewrite map_app,<- app_assoc.
    apply (FunctionExecution.lift_trap caller n ls below rest s f [BI_const (VAL_int32 k);i]).
    apply rt_step. exact H0.
Qed.
End Combined.
