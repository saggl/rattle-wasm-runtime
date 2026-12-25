(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith ZArith Lia Relations.Relation_Operators.
From Wasm Require Import bytes datatypes operations opsem interpreter_func.
From Proof Require Import IndexDecoding BodyStream SegmentPlacement GlobalValues StoreViews LinkedStores Instantiation.
Import ListNotations interpreter_func.EmptyHost.

Definition flat dat := map octet (memory_list.ml_data dat).

Lemma byte_step dat i b pages size :
  memory_agrees (size,pages) (flat dat) -> i < size ->
  exists next, memory_list.mem_update (N.of_nat i) b dat = Some next /\
    memory_agrees (size,put pages i (octet b)) (flat next).
Proof.
  intros [len [small same]] bound. cbn [fst snd] in len, small, same.
  assert (i < List.length (memory_list.ml_data dat)) as inside.
  { unfold flat in len. rewrite map_length in len. now subst size. }
  assert ((N.of_nat i <? N.of_nat (List.length (memory_list.ml_data dat)))%N = true) as lt by (clear -inside; apply N.ltb_lt; lia).
  unfold memory_list.mem_update. rewrite lt, Nat2N.id.
  eexists. split; [reflexivity|].
  assert (forall n xs, map octet (seq.take n xs) = firstn n (map octet xs)) as take_map.
  { induction n; intros [|x xs]; cbn; auto. now rewrite IHn. }
  assert (forall n xs, map octet (seq.drop n xs) = skipn n (map octet xs)) as drop_map.
  { induction n; intros [|x xs]; cbn; auto. }
  unfold memory_agrees, flat. cbn [memory_list.ml_data fst snd].
  rewrite !map_app, take_map, drop_map.
  change (size = List.length (splice (flat dat) i [octet b]) /\
    size <= 2^32 /\ same_bytes (put pages i (octet b)) (splice (flat dat) i [octet b])).
  assert (i + List.length [octet b] <= List.length (flat dat)) as fits.
  { clear -len bound. cbn [List.length]. lia. }
  rewrite splice_size by exact fits. split; [exact len|]. split; [exact small|].
  intros j ok. rewrite splice_size in ok by exact fits.
  rewrite put_read, splice_read by exact fits.
  specialize (same j ok). clear -same. cbn [List.length].
  destruct (Nat.eq_dec j i) as [->|ne].
  - now rewrite Nat.leb_refl, Nat.sub_diag.
  - destruct (Nat.leb i j) eqn:le; [|exact same].
    apply Nat.leb_le in le. rewrite (proj2 (Nat.ltb_ge (j-i) 1) ltac:(lia)). exact same.
Qed.

Definition step start (acc : nat * option memory_list.memory_list) :=
  let '(i,current) := acc in fun b =>
  (i+1, match current with
        | Some dat => memory_list.mem_update (start + N.of_nat i)%N b dat
        | None => None end).

Lemma byte_steps start bs i dat pages size :
  memory_agrees (size,pages) (flat dat) ->
  N.to_nat start + i + List.length bs <= size ->
  exists count next, fold_left (step start) bs (i,Some dat) = (count,Some next) /\
    memory_agrees (size,StoreViews.write_bytes pages (N.to_nat start + i) (map octet bs)) (flat next).
Proof.
  revert i dat pages. induction bs as [|b bs ih]; intros i dat pages same bound.
  - exists i,dat. auto.
  - cbn [List.length] in bound. set (j:=N.to_nat start + i) in *.
    assert (j < size) as inside by lia.
    destruct (byte_step dat j b pages size same inside) as [next [changed updated]].
    cbn [fold_left step map StoreViews.write_bytes]. unfold cond, ltb.
    replace (start + N.of_nat i)%N with (N.of_nat j) by (unfold j; lia).
    rewrite changed, (proj2 (Nat.ltb_lt j _) (Nat.lt_le_trans _ _ _ inside (proj1 (proj2 same)))).
    unfold j. rewrite <- Nat.add_assoc. apply ih; [exact updated|unfold j in bound; lia].
Qed.

Definition payload width v :=
  bytes_takefill Integers.Byte.zero width (bits v).

Lemma payload_size width v : List.length (payload width v) = width.
Proof.
  unfold payload. generalize (bits v). induction width; intros [|x xs]; cbn; auto.
Qed.

Lemma store_bytes m n off width v pages size :
  memory_agrees (size,pages) (flat (mem_data m)) ->
  let start := N.to_nat (n + off) in
  if Nat.leb (start + width) size then
    exists next, store m n off (bits v) width = Some next /\
      memory_agrees (size,StoreViews.write_bytes pages start (map octet (payload width v)))
        (flat (mem_data next))
  else store m n off (bits v) width = None.
Proof.
  intros same start. pose proof (proj1 same) as len.
  unfold flat in len. cbn [fst] in len. rewrite map_length in len.
  change (size = List.length (memory_list.ml_data (mem_data m))) in len.
  unfold store, mem_length, memory_list.mem_length.
  destruct (Nat.leb _ _) eqn:ok.
  - apply Nat.leb_le in ok.
    assert (test : (n + off + N.of_nat width <= N.of_nat (List.length (memory_list.ml_data (mem_data m))))%N).
    { clear -len ok. rewrite <- len, <- (N2Nat.id (n + off)%N), <- Nat2N.inj_add. fold start. lia. }
    rewrite (proj2 (N.leb_le _ _) test).
    destruct (byte_steps (n+off)%N (payload width v) 0 (mem_data m) pages size same)
      as [count [next [written agree]]]; [now rewrite Nat.add_0_r,payload_size|].
    rewrite Nat.add_0_r in agree. exists (Build_memory next (mem_max_opt m)).
    split; [|exact agree]. unfold operations.write_bytes, list_extra.fold_lefti.
    change (match (let '(_,acc) := fold_left (step (n+off)%N) (payload width v) (0,Some (mem_data m)) in acc) with
            | Some d => Some (Build_memory d (mem_max_opt m)) | None => None end = Some (Build_memory next (mem_max_opt m))).
    now rewrite written.
  - apply Nat.leb_gt in ok.
    assert (test : (N.of_nat (List.length (memory_list.ml_data (mem_data m))) < n + off + N.of_nat width)%N).
    { clear -len ok. rewrite <- len, <- (N2Nat.id (n + off)%N), <- Nat2N.inj_add. fold start. lia. }
    rewrite (proj2 (N.leb_gt _ _) test). reflexivity.
Qed.

Lemma replace_memory bases st s i m size pages next updated :
  agrees bases st s ->
  nth_error (memories st) i = Some (size,pages) ->
  nth_error (s_mems s) i = Some m ->
  memory_agrees (size,updated) (flat (mem_data next)) ->
  agrees bases (State (globals st) (StoreViews.set (memories st) i (size,updated)) (histories st))
    (upd_s_mem s (seq.set_nth next (s_mems s) i next)).
Proof.
  intros [gs [ms ts]] image found written. split; [exact gs|]. split; [|exact ts].
  unfold buffers in *. cbn [memories upd_s_mem s_mems].
  revert i ms image found. generalize (memories st) as ys, (s_mems s) as xs.
  intros ys xs. revert xs. induction ys as [|y ys ih];
    intros [|x xs] [|i] paired hit at_i; try discriminate;
    inversion paired; subst; constructor; auto.
Qed.

Lemma memory_at st (s : store_record) i m size pages :
  Forall2 memory_agrees (memories st) (buffers s) ->
  nth_error (memories st) i = Some (size,pages) ->
  nth_error (s_mems s) i = Some m ->
  memory_agrees (size,pages) (flat (mem_data m)).
Proof.
  unfold buffers. generalize (memories st) as ys, (s_mems s) as xs.
  intros ys xs. revert xs i. induction ys as [|y ys ih];
    intros [|x xs] [|i] paired hit at_i; try discriminate.
  - inversion paired; subst. injection hit as ->. injection at_i as ->. assumption.
  - inversion paired; subst. eapply ih; eassumption.
Qed.

Definition store_width t packed :=
  match packed with Some tp => tp_length tp | None => t_length t end.

Definition effective k off := N.to_nat (Wasm_int.N_of_uint i32m k + off).

Lemma selected bases st s i size pages :
  agrees bases st s -> nth_error (memories st) i = Some (size,pages) ->
  exists m, nth_error (s_mems s) i = Some m.
Proof.
  intros [_ [paired _]] hit. apply ModuleValidation.paired_length in paired.
  unfold buffers in paired. rewrite map_length in paired.
  destruct (nth_error (s_mems s) i) eqn:found; [eauto|].
  apply nth_error_None in found. rewrite <- paired in found.
  apply nth_error_None in found. congruence.
Qed.

(* Check the complete effective range before updating the first byte.
   WasmCert supplies the numeric representation and packed truncation. *)
Theorem execute_store bases st s f i size pages k v t packed align off :
  agrees bases st s ->
  types_agree t v = true ->
  nth_error (inst_memory (f_inst f)) 0 = Some i ->
  nth_error (memories st) i = Some (size,pages) ->
  let width := store_width t packed in
  let start := effective k off in
  let code := [AI_basic (BI_const (VAL_int32 k)); AI_basic (BI_const v);
               AI_basic (BI_store t packed align off)] in
  if Nat.leb (start + width) size then
    let updated := StoreViews.write_bytes pages start (map octet (payload width v)) in
    exists final,
      reduce (host_instance:=host_instance) tt s f code tt final f [] /\
      agrees bases (State (globals st) (StoreViews.set (memories st) i (size,updated))
        (histories st)) final
  else reduce (host_instance:=host_instance) tt s f code tt s f [AI_trap].
Proof.
  intros same typed index image width start code.
  destruct (selected _ _ _ _ _ _ same image) as [m hit].
  assert (smem_ind s (f_inst f) = Some i) as addr.
  { unfold smem_ind. destruct (inst_memory (f_inst f)); exact index. }
  pose proof (memory_at _ _ _ _ _ _ (proj1 (proj2 same)) image hit) as old.
  pose proof (store_bytes m (Wasm_int.N_of_uint i32m k) off width v pages size old) as effect.
  cbn zeta in effect. unfold effective in start. fold start in effect.
  destruct (Nat.leb _ _) eqn:ok.
  - destruct effect as [next [changed updated]].
    exists (upd_s_mem s (seq.set_nth next (s_mems s) i next)). split.
    + unfold code, store_width in *. destruct packed.
      * eapply r_store_packed_success; eassumption.
      * eapply r_store_success; eassumption.
    + eapply replace_memory; eassumption.
  - unfold code, store_width in *. destruct packed.
    + eapply r_store_packed_failure; eassumption.
    + eapply r_store_failure; eassumption.
Qed.

Definition store_code k v t packed align off rest :=
  BI_const (VAL_int32 k) :: BI_const v :: BI_store t packed align off :: rest.

(* Independent of the WasmCert store and reduction relation. A trap
   discards the suffix, leaving the state reached by earlier writes. *)
Inductive stores (inst : instance) :
    state -> list basic_instruction -> state -> stop -> Prop :=
| ended st code how :
    simple_body code = Some how -> stores inst st code st how
| stored st i size pages k v t packed align off rest final how :
    types_agree t v = true ->
    nth_error (inst_memory inst) 0 = Some i ->
    nth_error (memories st) i = Some (size,pages) ->
    effective k off + store_width t packed <= size ->
    let updated := StoreViews.write_bytes pages (effective k off)
      (map octet (payload (store_width t packed) v)) in
    stores inst (State (globals st) (StoreViews.set (memories st) i (size,updated))
      (histories st)) rest final how ->
    stores inst st (store_code k v t packed align off rest) final how
| outside st i size pages k v t packed align off rest :
    types_agree t v = true ->
    nth_error (inst_memory inst) 0 = Some i ->
    nth_error (memories st) i = Some (size,pages) ->
    size < effective k off + store_width t packed ->
    stores inst st (store_code k v t packed align off rest) st Trapped.

Lemma store_steps bases inst st code final how locals caller :
  stores inst st code final how ->
  forall s, agrees bases st s ->
    exists after, agrees bases final after /\
      reduce_trans (host_instance:=host_instance)
        (running s caller (Build_frame locals inst) code)
        (tt,after,caller,terminal_code how).
Proof.
  intros steps. induction steps as [st code how end_ok|
    st i size pages k v t packed align off rest final how typed index hit fits updated _ ih|
    st i size pages k v t packed align off rest typed index hit outside]; intros s same.
  - exists s. split; [exact same|now apply simple_steps].
  - pose proof (execute_store _ _ _ (Build_frame locals inst) _ _ _ k v t packed align off
      same typed index hit) as step_ok.
    cbn zeta in step_ok.
    rewrite (proj2 (Nat.leb_le _ _) fits) in step_ok.
    destruct step_ok as [mid [step_ok next]].
    destruct (ih mid next) as [after [post finish]].
    exists after. split; [exact post|]. eapply rt_trans; [|exact finish].
    apply rt_step. unfold reduce_tuple,running. apply r_local.
    eapply r_label with (lh:=LH_rec [] 0 [] (LH_base [] (to_e_list rest)) []);
      [exact step_ok|reflexivity|reflexivity].
  - pose proof (execute_store _ _ _ (Build_frame locals inst) _ _ _ k v t packed align off
      same typed index hit) as step_ok.
    cbn zeta in step_ok.
    rewrite (proj2 (Nat.leb_gt _ _) outside) in step_ok.
    exists s. split; [exact same|].
    eapply rt_trans; [|apply propagate_trap with (callee:=Build_frame locals inst) (rest:=rest)].
    apply rt_step. unfold reduce_tuple,running. apply r_local.
    eapply r_label with (lh:=LH_rec [] 0 [] (LH_base [] (to_e_list rest)) []);
      [exact step_ok|reflexivity|reflexivity].
Qed.
