(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith ZArith Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import FunctionBridge SegmentPlacement Instantiation GlobalValues
  StoreViews LinkedStores MemoryWrites MemoryLoads MemoryGrowth MemoryExecution ControlExecution CallDispatch.
Import ListNotations interpreter_func.EmptyHost.

Definition result_code (result : option (list datatypes.value)) :=
  match result with Some vs => v_to_e_list vs | None => [AI_trap] end.

(* Suspend the caller across all of the callee's intermediate states. *)
Definition suspended (caller : frame) n ls stack rest
    (config : unit * store_record * frame * list administrative_instruction) :=
  let '(hs,s,f,es) := config in
  (hs,s,caller,[AI_local n f [AI_label n [] (wrap ls (lfill (LH_base stack (to_e_list rest)) es))]]).

Lemma lift_steps caller n ls stack rest x y :
  reduce_trans (host_instance:=host_instance) x y ->
  reduce_trans (host_instance:=host_instance)
    (suspended caller n ls stack rest x) (suspended caller n ls stack rest y).
Proof.
  intros steps. induction steps as [x y step|x|x y z _ left _ right].
  - destruct x as [[[[ ] s] f] es], y as [[[[ ] s'] f'] es'].
    apply rt_step. unfold reduce_tuple in *. cbn [suspended]. apply lift_frame.
    eapply r_label with (lh:=LH_base stack (to_e_list rest)); [exact step|reflexivity|reflexivity].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Lemma lift_body caller n ls stack rest s f code after vs :
  reduce_trans (host_instance:=host_instance)
    (tt,s,f,to_e_list code) (tt,after,f,v_to_e_list vs) ->
  reduce_trans (host_instance:=host_instance)
    (body_at s caller f n ls (surround stack code rest))
    (body_at after caller f n ls (surround stack (map BI_const vs) rest)).
Proof.
  intros steps. unfold body_at. rewrite <- !surround_code, constants.
  exact (lift_steps caller n ls stack rest _ _ steps).
Qed.

Lemma lift_trap caller n ls stack rest s f code after :
  reduce_trans (host_instance:=host_instance)
    (tt,s,f,to_e_list code) (tt,after,f,[AI_trap]) ->
  reduce_trans (host_instance:=host_instance)
    (body_at s caller f n ls (surround stack code rest)) (tt,after,caller,[AI_trap]).
Proof.
  intros steps. unfold body_at. rewrite <- surround_code.
  eapply rt_trans; [exact (lift_steps caller n ls stack rest _ _ steps)|]. apply unwind.
Qed.

Lemma finish_body (s : store_record) caller f vs :
  reduce_trans (host_instance:=host_instance)
    (active_body s caller f (length vs) (map BI_const vs))
    (tt,s,caller,v_to_e_list vs).
Proof.
  unfold active_body. rewrite constants.
  pose proof (const_values vs) as all.
  eapply rt_trans with (y:=(tt,s,caller,[AI_local (length vs) f (v_to_e_list vs)])).
  - apply rt_step. unfold reduce_tuple. apply r_local. apply r_simple. now apply rs_label_const.
  - apply rt_step. unfold reduce_tuple. apply r_simple. apply rs_local_const; [exact all|].
    unfold v_to_e_list. apply map_length.
Qed.

Definition call_code args selector j := surround args (call_instruction selector j) [].

Lemma call_steps (s : store_record) f selector j a args results locals body owner after result :
  resolves (layout s) f selector j a (FC_func_native owner (Tf (map typeof args) results) locals body) ->
  nth_error (s_funcs s) a = Some (FC_func_native owner (Tf (map typeof args) results) locals body) ->
  reduce_trans (host_instance:=host_instance)
    (active_body s f (Build_frame (seq.cat args (n_zeros locals)) owner) (length results) body)
    (tt,after,f,result) ->
  reduce_trans (host_instance:=host_instance)
    (tt,s,f,to_e_list (call_code args selector j)) (tt,after,f,result).
Proof.
  intros index closure steps.
  eapply rt_trans; [|eapply rt_trans; [eapply enter_function; exact closure|exact steps]].
  apply rt_step. unfold reduce_tuple, call_code. rewrite <- surround_code.
  eapply r_label with (lh:=LH_base args []);
    [exact (dispatch _ _ _ _ _ _ index closure)|reflexivity|reflexivity].
Qed.

Definition callee_frame owner args locals :=
  Build_frame (seq.cat args (n_zeros locals)) owner.

(* Finite derivations may contain recursive calls and any number of
   loop iterations. None means a trap. Some [] is a normal void return. *)
Inductive runs (budget : N) (env : environment) :
    frame -> list value_type -> list label -> state -> list basic_instruction ->
    state -> option (list datatypes.value) -> Prop :=
| ended f st vs :
    runs budget env f (map typeof vs) [] st (map BI_const vs) st (Some vs)
| returned f ls st stack vs rest :
    runs budget env f (map typeof vs) ls st
      (surround stack (map BI_const vs ++ [BI_return]) rest) st (Some vs)
| branch_out f ls st stack vs rest :
    runs budget env f (map typeof vs) ls st (branch_code stack vs (length ls) rest) st (Some vs)
| branched f ts inner l outer st stack vs rest final result :
    length vs = arity l ->
    runs budget env f ts outer st (surround (pending l) (map BI_const vs ++ continuation l) (suffix l))
      final result ->
    runs budget env f ts (inner ++ l :: outer) st (branch_code stack vs (length inner) rest) final result
| stepped f ts ls st code f' ls' code' final result :
    control f ls code f' ls' code' ->
    runs budget env f' ts ls' st code' final result ->
    runs budget env f ts ls st code final result
| continued f ts ls st stack code rest next values final result :
    operation (declarations env) f st code (Some (next,values)) ->
    runs budget env f ts ls next (surround stack values rest) final result ->
    runs budget env f ts ls st (surround stack code rest) final result
| failed f ts ls st stack code rest :
    operation (declarations env) f st code None ->
    runs budget env f ts ls st (surround stack code rest) st None
| measured f ts ls st stack rest i size pages final result :
    nth_error (inst_memory (f_inst f)) 0 = Some i ->
    nth_error (memories st) i = Some (size,pages) ->
    runs budget env f ts ls st (surround stack [BI_const (size_value (count_pages size))] rest) final result ->
    runs budget env f ts ls st (surround stack [BI_current_memory] rest) final result
| grew f ts ls st stack rest i size pages maximum c next v left final result :
    nth_error (inst_memory (f_inst f)) 0 = Some i ->
    nth_error (memories st) i = Some (size,pages) ->
    nth_error (memory_limits env) i = Some (Integers.Byte.zero,maximum) ->
    N.of_nat size = (count_pages size * page_size)%N ->
    grow_result st i pages size maximum c (budget - used (memories st))%N = (next,v,left) ->
    runs budget env f ts ls next (surround stack [BI_const v] rest) final result ->
    runs budget env f ts ls st (surround stack [BI_const (VAL_int32 c); BI_grow_memory] rest) final result
| invalid_call f ts ls st stack c j rest :
    rejected env f c j ->
    runs budget env f ts ls st (surround stack (call_instruction (Some c) j) rest) st None
| called f ts ls st stack args selector j rest a owner results locals body next vs final result :
    resolves env f selector j a (FC_func_native owner (Tf (map typeof args) results) locals body) ->
    nth_error (functions_of env) a = Some (FC_func_native owner (Tf (map typeof args) results) locals body) ->
    runs budget env (callee_frame owner args locals) results [] st body next (Some vs) ->
    runs budget env f ts ls next (surround stack (map BI_const vs) rest) final result ->
    runs budget env f ts ls st (surround stack (call_code args selector j) rest) final result
| trapped_call f ts ls st stack args selector j rest a owner results locals body final :
    resolves env f selector j a (FC_func_native owner (Tf (map typeof args) results) locals body) ->
    nth_error (functions_of env) a = Some (FC_func_native owner (Tf (map typeof args) results) locals body) ->
    runs budget env (callee_frame owner args locals) results [] st body final None ->
    runs budget env f ts ls st (surround stack (call_code args selector j) rest) final None.

Definition executes budget env f ts := runs budget env f ts [].

Lemma result_types budget env f ts st code final result :
  executes budget env f ts st code final result ->
  match result with Some vs => map typeof vs = ts | None => True end.
Proof. unfold executes. intros body. induction body; auto. Qed.

Theorem execution_steps bases budget env f ts ls st code final result :
  runs budget env f ts ls st code final result ->
  forall s caller, agrees bases st s -> layout s = env ->
    exists after, agrees bases final after /\ layout after = env /\
      reduce_trans (host_instance:=host_instance)
        (body_at s caller f (length ts) ls code)
        (tt,after,caller,result_code result).
Proof.
  intros steps. induction steps as
    [f st vs|f ls st stack vs rest|f ls st stack vs rest|
     f ts inner l outer st stack vs rest final result count _ ih|
     f ts ls st code f' ls' code' final result step _ ih|
     f ts ls st stack code rest next values final result op _ ih|
     f ts ls st stack code rest op|
     f ts ls st stack rest i size pages final result index image _ ih|
     f ts ls st stack rest i size pages maximum c next v left final result index image info aligned growth _ ih|
     f ts ls st stack c j rest bad|
     f ts ls st stack args selector j rest a owner results locals body next vs final result index closure _ sub _ ih|
     f ts ls st stack args selector j rest a owner results locals body final index closure _ sub];
     intros s caller same fixed.
  - exists s. split; [exact same|]. split; [exact fixed|]. rewrite map_length. apply finish_body.
  - exists s. split; [exact same|]. split; [exact fixed|]. rewrite map_length. apply explicit_return.
  - exists s. split; [exact same|]. split; [exact fixed|]. rewrite map_length. apply branch_exit.
  - destruct (ih s caller same fixed) as [after [post [stable finish]]].
    exists after. split; [exact post|]. split; [exact stable|].
    eapply rt_trans; [now apply branch_step|exact finish].
  - destruct (ih s caller same fixed) as [after [post [stable finish]]].
    exists after. split; [exact post|]. split; [exact stable|].
    eapply rt_trans; [exact (control_step _ _ _ _ _ _ _ _ _ step)|exact finish].
  - rewrite <- fixed in op.
    destruct (operation_step _ _ _ _ _ _ same op) as [mid [agree [unchanged step]]].
    rewrite fixed in unchanged.
    destruct (ih mid caller agree unchanged) as [after [post [stable finish]]].
    exists after. split; [exact post|]. split; [exact stable|].
    eapply rt_trans; [|exact finish]. now apply single_step.
  - exists s. split; [exact same|]. split; [exact fixed|].
    rewrite <- fixed in op. apply lift_trap. apply rt_step. exact (operation_step _ _ _ _ _ _ same op).
  - destruct (ih s caller same fixed) as [after [post [stable finish]]].
    exists after. split; [exact post|]. split; [exact stable|].
    destruct (selected _ _ _ _ _ _ same image) as [m hit].
    pose proof (memory_at _ _ _ _ _ _ (proj1 (proj2 same)) image hit) as old.
    eapply rt_trans; [|exact finish]. apply single_step.
    eapply r_current_memory; [|exact hit|exact (page_count _ _ _ old)].
    unfold smem_ind. destruct (inst_memory (f_inst f)); exact index.
  - rewrite <- fixed in info.
    pose proof (execute_growth _ _ _ _ _ _ _ _ c (budget - used (memories st))%N
      same index image info aligned) as step. rewrite growth in step.
    destruct step as [ms [limits_ok [agree reduce_grow]]].
    assert (layout (upd_s_mem s ms) = env) as unchanged.
    { rewrite <- fixed. unfold layout, GlobalValues.tables.
      cbn [upd_s_mem s_funcs s_globals s_mems s_tables]. now rewrite limits_ok. }
    destruct (ih _ caller agree unchanged) as [after [post [stable finish]]].
    exists after. split; [exact post|]. split; [exact stable|].
    eapply rt_trans; [|exact finish]. apply single_step. exact reduce_grow.
  - exists s. split; [exact same|]. split; [exact fixed|].
    rewrite <- fixed in bad. apply lift_trap. apply rt_step. exact (rejected_step _ _ _ _ bad).
  - destruct (sub s f same fixed) as [mid [agree [unchanged nested]]].
    destruct (ih mid caller agree unchanged) as [after [post [stable finish]]].
    exists after. split; [exact post|]. split; [exact stable|].
    eapply rt_trans; [|exact finish]. apply lift_body.
    rewrite <- fixed in index, closure. eapply call_steps; [exact index|exact closure|exact nested].
  - destruct (sub s f same fixed) as [after [post [stable nested]]].
    exists after. split; [exact post|]. split; [exact stable|].
    apply lift_trap. rewrite <- fixed in index, closure.
    eapply call_steps; [exact index|exact closure|exact nested].
Qed.

Theorem execute_invocation bases budget s st a args owner results locals body final result caller :
  agrees bases st s ->
  nth_error (s_funcs s) a = Some (FC_func_native owner (Tf (map typeof args) results) locals body) ->
  executes budget (layout s) (callee_frame owner args locals) results st body final result ->
  exists after, agrees bases final after /\ layout after = layout s /\
    reduce_trans (host_instance:=host_instance)
      (tt,s,caller,seq.cat (v_to_e_list args) [AI_invoke a])
      (tt,after,caller,result_code result).
Proof.
  intros same closure body_steps.
  destruct (execution_steps _ _ _ _ _ _ _ _ _ _ body_steps s caller same eq_refl)
    as [after [post [fixed steps]]].
  exists after. split; [exact post|]. split; [exact fixed|].
  eapply rt_trans; [eapply enter_function; exact closure|exact steps].
Qed.

(* A destination can alias the source. Read the original bytes, add
   at the chosen integer width, then serialize only the requested bytes. *)
Theorem load_add_store budget env f ts st i size pages src dst t op read_pack write_pack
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
  executes budget env f ts (State (globals st) (StoreViews.set (memories st) i (size,written))
    (histories st)) rest final how ->
  executes budget env f ts st
    (BI_const (VAL_int32 dst) :: BI_const (VAL_int32 src) :: BI_load t read_pack read_align read_off ::
     BI_const (of_word t amount) :: BI_binop t (Binop_i BOI_add) ::
     BI_store t write_pack write_align write_off :: rest) final how.
Proof.
  intros row unsigned integer index image source destination n inside fits x sum written finish.
  pose proof (read_memory (declarations env) f st i size pages src op t read_pack read_align read_off
    row index image) as load.
  cbn zeta in load. fold source x in load. rewrite unsigned in load.
  specialize (load (fun _ => eq_refl)). rewrite (proj2 (Nat.leb_le _ _) inside) in load.
  pose proof (addition (declarations env) f st t x amount integer) as add.
  assert (types_agree t sum = true) as typed by (unfold sum; destruct t; reflexivity).
  pose proof (write_memory (declarations env) f st i size pages dst sum t write_pack write_align write_off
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
