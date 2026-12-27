(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith ZArith Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import FunctionBridge SegmentPlacement Instantiation GlobalValues
  StoreViews LinkedStores MemoryWrites MemoryLoads MemoryExecution.
Import ListNotations interpreter_func.EmptyHost.

Definition result_code (result : option (list datatypes.value)) :=
  match result with Some vs => v_to_e_list vs | None => [AI_trap] end.

(* Lift every step of a call into its caller, including intermediate
   changes to the store. Only the inner frame can change during the call. *)
Definition suspended (caller : frame) n stack rest
    (config : unit * store_record * frame * list administrative_instruction) :=
  let '(hs,s,f,es) := config in
  (hs,s,caller,[AI_local n f [AI_label n [] (lfill (LH_base stack (to_e_list rest)) es)]]).

Lemma lift_steps caller n stack rest x y :
  reduce_trans (host_instance:=host_instance) x y ->
  reduce_trans (host_instance:=host_instance)
    (suspended caller n stack rest x) (suspended caller n stack rest y).
Proof.
  intros steps. induction steps as [x y step|x|x y z _ left _ right].
  - destruct x as [[[hs s] f] es], y as [[[hs' s'] f'] es'].
    apply rt_step. unfold reduce_tuple in *. cbn [suspended]. apply r_local.
    eapply r_label with (lh:=LH_rec [] n [] (LH_base stack (to_e_list rest)) []);
      [exact step|reflexivity|reflexivity].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Lemma lift_body caller n stack rest s f code after values :
  reduce_trans (host_instance:=host_instance)
    (tt,s,f,to_e_list code) (tt,after,f,to_e_list values) ->
  reduce_trans (host_instance:=host_instance)
    (active_body s caller f n (surround stack code rest))
    (active_body after caller f n (surround stack values rest)).
Proof.
  intros steps. unfold active_body. rewrite <- !surround_code.
  exact (lift_steps caller n stack rest _ _ steps).
Qed.

Lemma lift_trap caller n stack rest s f code after :
  reduce_trans (host_instance:=host_instance)
    (tt,s,f,to_e_list code) (tt,after,f,[AI_trap]) ->
  reduce_trans (host_instance:=host_instance)
    (active_body s caller f n (surround stack code rest)) (tt,after,caller,[AI_trap]).
Proof.
  intros steps. unfold active_body. rewrite <- surround_code.
  eapply rt_trans; [exact (lift_steps caller n stack rest _ _ steps)|].
  apply propagate_trap.
Qed.

Lemma constants vs : to_e_list (map BI_const vs) = v_to_e_list vs.
Proof. induction vs; [reflexivity|exact (f_equal (cons (v_to_e a)) IHvs)]. Qed.

Lemma finish_body (s : store_record) caller f vs :
  reduce_trans (host_instance:=host_instance)
    (active_body s caller f (length vs) (map BI_const vs))
    (tt,s,caller,v_to_e_list vs).
Proof.
  unfold active_body. rewrite constants.
  assert (const_list (v_to_e_list vs) = true) as all by (induction vs; [reflexivity|exact IHvs]).
  eapply rt_trans with (y:=(tt,s,caller,[AI_local (length vs) f (v_to_e_list vs)])).
  - apply rt_step. unfold reduce_tuple. apply r_local. apply r_simple. now apply rs_label_const.
  - apply rt_step. unfold reduce_tuple. apply r_simple. apply rs_local_const; [exact all|].
    unfold v_to_e_list. apply map_length.
Qed.

Definition call_code args j := map BI_const args ++ [BI_call j].

Lemma call_steps (s : store_record) f j a args results locals body owner after result :
  nth_error (inst_funcs (f_inst f)) j = Some a ->
  nth_error (s_funcs s) a = Some (FC_func_native owner (Tf (map typeof args) results) locals body) ->
  reduce_trans (host_instance:=host_instance)
    (active_body s f (Build_frame (seq.cat args (n_zeros locals)) owner) (length results) body)
    (tt,after,f,result) ->
  reduce_trans (host_instance:=host_instance)
    (tt,s,f,to_e_list (call_code args j)) (tt,after,f,result).
Proof.
  intros index closure steps.
  eapply rt_trans; [|eapply rt_trans; [eapply enter_function; exact closure|exact steps]].
  apply rt_step. unfold reduce_tuple.
  eapply r_label with (lh:=LH_base args []) (es:=[AI_basic (BI_call j)]) (es':=[AI_invoke a]).
  - apply r_call. exact index.
  - exact (surround_code args [BI_call j] []).
  - reflexivity.
Qed.

Lemma explicit_return (s : store_record) caller f stack vs rest :
  reduce_trans (host_instance:=host_instance)
    (active_body s caller f (length vs) (surround stack (map BI_const vs ++ [BI_return]) rest))
    (tt,s,caller,v_to_e_list vs).
Proof.
  unfold active_body. rewrite <- surround_code.
  apply rt_step. unfold reduce_tuple. apply r_simple.
  eapply rs_return with (lh:=LH_rec [] (length vs) [] (LH_base stack (to_e_list rest)) []).
  - induction vs; [reflexivity|exact IHvs].
  - unfold v_to_e_list. apply map_length.
  - change (map BI_const vs ++ [BI_return]) with (surround vs [BI_return] []).
    rewrite <- surround_code. reflexivity.
Qed.

Definition callee_frame owner args locals :=
  Build_frame (seq.cat args (n_zeros locals)) owner.

(* Each direct call looks up its address in the calling instance. Resolve
   the closure once in the fixed layout, then execute with its own frame.
   None means a trap. Some [] is a normal return without a result. *)
Inductive executes (env : list function_closure * list global_type) :
    frame -> list value_type -> state -> list basic_instruction ->
    state -> option (list datatypes.value) -> Prop :=
| ended f st vs :
    executes env f (map typeof vs) st (map BI_const vs) st (Some vs)
| returned f st stack vs rest :
    executes env f (map typeof vs) st
      (surround stack (map BI_const vs ++ [BI_return]) rest) st (Some vs)
| continued f ts st stack code rest next values final result :
    operation (snd env) f st code (Some (next,values)) ->
    executes env f ts next (surround stack values rest) final result ->
    executes env f ts st (surround stack code rest) final result
| failed f ts st stack code rest :
    operation (snd env) f st code None ->
    executes env f ts st (surround stack code rest) st None
| called f ts st stack args j rest a owner results locals body next vs final result :
    nth_error (inst_funcs (f_inst f)) j = Some a ->
    nth_error (fst env) a = Some (FC_func_native owner (Tf (map typeof args) results) locals body) ->
    executes env (callee_frame owner args locals) results st body next (Some vs) ->
    executes env f ts next (surround stack (map BI_const vs) rest) final result ->
    executes env f ts st (surround stack (call_code args j) rest) final result
| trapped_call f ts st stack args j rest a owner results locals body final :
    nth_error (inst_funcs (f_inst f)) j = Some a ->
    nth_error (fst env) a = Some (FC_func_native owner (Tf (map typeof args) results) locals body) ->
    executes env (callee_frame owner args locals) results st body final None ->
    executes env f ts st (surround stack (call_code args j) rest) final None.

Lemma result_types env f ts st code final result :
  executes env f ts st code final result ->
  match result with Some vs => map typeof vs = ts | None => True end.
Proof. intros body. induction body; auto. Qed.

Theorem execution_steps bases env f ts st code final result :
  executes env f ts st code final result ->
  forall s caller, agrees bases st s -> layout s = env ->
    exists after, agrees bases final after /\ layout after = env /\
      reduce_trans (host_instance:=host_instance)
        (active_body s caller f (length ts) code)
        (tt,after,caller,result_code result).
Proof.
  intros steps. induction steps as
    [f st vs|f st stack vs rest|f ts st stack code rest next values final result op _ ih|
     f ts st stack code rest op|
     f ts st stack args j rest a owner results locals body next vs final result index closure _ sub _ ih|
     f ts st stack args j rest a owner results locals body final index closure _ sub];
     intros s caller same fixed.
  - exists s. split; [exact same|]. split; [exact fixed|]. rewrite map_length. apply finish_body.
  - exists s. split; [exact same|]. split; [exact fixed|]. rewrite map_length. apply explicit_return.
  - rewrite <- fixed in op.
    destruct (operation_step _ _ _ _ _ _ same op) as [mid [agree [unchanged step]]].
    rewrite fixed in unchanged.
    destruct (ih mid caller agree unchanged) as [after [post [stable finish]]].
    exists after. split; [exact post|]. split; [exact stable|].
    eapply rt_trans; [|exact finish]. apply lift_body. apply rt_step. exact step.
  - exists s. split; [exact same|]. split; [exact fixed|].
    rewrite <- fixed in op. apply lift_trap. apply rt_step. exact (operation_step _ _ _ _ _ _ same op).
  - destruct (sub s f same fixed) as [mid [agree [unchanged nested]]].
    destruct (ih mid caller agree unchanged) as [after [post [stable finish]]].
    exists after. split; [exact post|]. split; [exact stable|].
    eapply rt_trans; [|exact finish]. apply lift_body. rewrite constants.
    rewrite <- fixed in closure. eapply call_steps; [exact index|exact closure|exact nested].
  - destruct (sub s f same fixed) as [after [post [stable nested]]].
    exists after. split; [exact post|]. split; [exact stable|].
    apply lift_trap. rewrite <- fixed in closure.
    eapply call_steps; [exact index|exact closure|exact nested].
Qed.

Theorem execute_invocation bases s st a args owner results locals body final result caller :
  agrees bases st s ->
  nth_error (s_funcs s) a = Some (FC_func_native owner (Tf (map typeof args) results) locals body) ->
  executes (layout s) (callee_frame owner args locals) results st body final result ->
  exists after, agrees bases final after /\ layout after = layout s /\
    reduce_trans (host_instance:=host_instance)
      (tt,s,caller,seq.cat (v_to_e_list args) [AI_invoke a])
      (tt,after,caller,result_code result).
Proof.
  intros same closure body_steps.
  destruct (execution_steps _ _ _ _ _ _ _ _ body_steps s caller same eq_refl)
    as [after [post [fixed steps]]].
  exists after. split; [exact post|]. split; [exact fixed|].
  eapply rt_trans; [eapply enter_function; exact closure|exact steps].
Qed.

(* A destination can alias the source. Read the original bytes, add
   at the chosen integer width, then serialize only the requested bytes. *)
Theorem load_add_store env f ts st i size pages src dst t op read_pack write_pack
    read_align write_align read_off write_off amount rest final how :
  access_at op (BI_load t read_pack) -> signed_load op = false ->
  is_int_t t = true ->
  nth_error (inst_memory (f_inst f)) 0 = Some i ->
  nth_error (memories st) i = Some (size,pages) ->
  let source := effective src read_off in
  let destination := effective dst write_off in
  let n := access_width t write_pack in
  source + width op <= size -> destination + n <= size ->
  let x := raw_word pages source (width op) in
  let sum := of_word t (x + amount) in
  let written := StoreViews.write_bytes pages destination (map octet (payload n sum)) in
  executes env f ts (State (globals st) (StoreViews.set (memories st) i (size,written))
    (histories st)) rest final how ->
  executes env f ts st
    (BI_const (VAL_int32 dst) :: BI_const (VAL_int32 src) :: BI_load t read_pack read_align read_off ::
     BI_const (of_word t amount) :: BI_binop t (Binop_i BOI_add) ::
     BI_store t write_pack write_align write_off :: rest) final how.
Proof.
  intros row unsigned integer index image source destination n inside fits x sum written finish.
  pose proof (read_memory (snd env) f st i size pages src op t read_pack read_align read_off
    row index image) as load.
  cbn zeta in load. fold source x in load. rewrite unsigned in load.
  specialize (load (fun _ => eq_refl)). rewrite (proj2 (Nat.leb_le _ _) inside) in load.
  pose proof (addition (snd env) f st t x amount integer) as add.
  assert (types_agree t sum = true) as typed by (unfold sum; destruct t; reflexivity).
  pose proof (write_memory (snd env) f st i size pages dst sum t write_pack write_align write_off
    typed index image) as store.
  cbn zeta in store. fold destination n in store. rewrite (proj2 (Nat.leb_le _ _) fits) in store.
  set (write := BI_store t write_pack write_align write_off).
  eapply continued with (stack:=[VAL_int32 dst])
    (rest:=BI_const (of_word t amount) :: BI_binop t (Binop_i BOI_add) :: write :: rest)
    (code:=[BI_const (VAL_int32 src); BI_load t read_pack read_align read_off]); [exact load|].
  eapply continued with (stack:=[VAL_int32 dst]) (rest:=write :: rest)
    (code:=[BI_const (of_word t x); BI_const (of_word t amount); BI_binop t (Binop_i BOI_add)]);
    [exact add|].
  eapply continued with (stack:=[]) (rest:=rest)
    (code:=[BI_const (VAL_int32 dst); BI_const sum; write]); [exact store|exact finish].
Qed.

Print Assumptions load_add_store.
Print Assumptions execute_invocation.
