(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith ZArith Lia.
From Wasm Require Import bytes datatypes operations opsem interpreter_func.
From Proof Require Import SegmentPlacement GlobalValues StoreViews LinkedStores MemoryWrites.
Import ListNotations interpreter_func.EmptyHost.

Definition count_pages size := (N.of_nat size / page_size)%N.
Definition permitted maximum total :=
  (N.leb total page_limit && match maximum with
  | Some cap => N.leb total cap
  | None => true
  end)%bool.

Lemma page_count m size pages :
  memory_agrees (size,pages) (flat (mem_data m)) ->
  mem_size m = count_pages size.
Proof.
  intros [len _]. unfold flat in len. cbn [fst] in len. rewrite map_length in len.
  unfold mem_size, count_pages, mem_length, memory_list.mem_length. now rewrite len.
Qed.

Lemma extend_bytes pages size xs n :
  memory_agrees (size,pages) xs -> size+n <= 2^32 ->
  memory_agrees (size+n,pages) (xs ++ repeat 0 n).
Proof.
  intros [len [_ [same tail]]] bound. cbn [fst snd] in len, same, tail.
  unfold memory_agrees. cbn [fst snd]. rewrite app_length, repeat_length.
  split; [now rewrite len|]. split; [exact bound|]. split.
  - intros j inside. destruct (lt_dec j (length xs)) as [small|past].
    + rewrite app_nth1 by assumption. now apply same.
    + rewrite app_nth2 by lia. rewrite nth_repeat. apply tail. lia.
  - intros j beyond. apply tail. eapply Nat.le_trans; [apply Nat.le_add_r|exact beyond].
Qed.

Definition grown m delta :=
  Build_memory (memory_list.mem_grow (delta * page_size)%N (mem_data m)) (mem_max_opt m).
Lemma grow_pages m size pages delta total :
  memory_agrees (size,pages) (flat (mem_data m)) ->
  memory_list.ml_init (mem_data m) = Integers.Byte.zero ->
  N.of_nat size = (count_pages size * page_size)%N ->
  total = (count_pages size + delta)%N ->
  permitted (mem_max_opt m) total = true ->
  mem_grow m delta = Some (grown m delta) /\
  memory_agrees (N.to_nat (total * page_size),pages) (flat (mem_data (grown m delta))).
Proof.
  intros same init aligned -> ok. unfold permitted in ok. apply Bool.andb_true_iff in ok.
  destruct ok as [limit cap]. split.
  - unfold mem_grow. rewrite (page_count _ _ _ same), limit.
    destruct (mem_max_opt m) eqn:maximum; [rewrite cap|]; unfold grown; now rewrite maximum.
  - unfold grown, flat. cbn [mem_data memory_list.mem_grow memory_list.ml_data].
    assert (forall n, map octet (repeat Integers.Byte.zero n) = repeat 0 n) as zeros.
    { induction n; [reflexivity|]. cbn [map repeat]. now rewrite IHn. }
    rewrite map_app, init, zeros, N.mul_add_distr_r, <- aligned, N2Nat.inj_add, Nat2N.id.
    apply extend_bytes; [exact same|].
    rewrite <- (Nat2N.id size) at 1. rewrite <- N2Nat.inj_add, aligned, <- N.mul_add_distr_r.
    replace (2^32) with (N.to_nat (page_limit * page_size)).
    + rewrite !N2Nat.inj_mul. apply Nat.mul_le_mono_r. apply N.leb_le in limit. clear - limit. lia.
    + change (N.to_nat (2 ^ 32) = 2 ^ 32). rewrite N2Nat.inj_pow. reflexivity.
Qed.

Definition size_value count :=
  VAL_int32 (Wasm_int.int_of_Z i32m (Z.of_nat (ssrnat.nat_of_bin count))).

Definition grow_result st i pages size maximum c left :=
  let old := count_pages size in
  let delta := Wasm_int.N_of_uint i32m c in
  let total := (old + delta)%N in
  if (permitted maximum total && N.leb delta left)%bool then
    (State (globals st)
      (StoreViews.set (memories st) i (N.to_nat (total * page_size),pages)) (histories st),
      size_value old, (left - delta)%N)
  else (st,VAL_int32 int32_minus_one,left).

Lemma execute_growth bases st s f i pages size maximum c left :
  agrees bases st s ->
  nth_error (inst_memory (f_inst f)) 0 = Some i ->
  nth_error (memories st) i = Some (size,pages) ->
  nth_error (limits (s_mems s)) i = Some (Integers.Byte.zero,maximum) ->
  N.of_nat size = (count_pages size * page_size)%N ->
  let '(next,value,_) := grow_result st i pages size maximum c left in
  exists ms,
    limits ms = limits (s_mems s) /\
    agrees bases next (upd_s_mem s ms) /\
    reduce (host_instance:=host_instance)
      tt s f [AI_basic (BI_const (VAL_int32 c));AI_basic BI_grow_memory]
      tt (upd_s_mem s ms) f [AI_basic (BI_const value)].
Proof.
  intros same index image info aligned.
  destruct (selected _ _ _ _ _ _ same image) as [m hit].
  assert (smem_ind s (f_inst f) = Some i) as addr.
  { unfold smem_ind. destruct (inst_memory (f_inst f)); exact index. }
  pose proof (memory_at _ _ _ _ _ _ (proj1 (proj2 same)) image hit) as old.
  unfold limits in info. rewrite nth_error_map, hit in info.
  cbn [option_map memory_info] in info. injection info as init cap. subst maximum.
  unfold grow_result. destruct (_ && _)%bool eqn:ok.
  - apply Bool.andb_true_iff in ok. destruct ok as [fits _].
    destruct (grow_pages _ _ _ _ _ old init aligned eq_refl fits) as [grew updated].
    set (next:=grown m (Wasm_int.N_of_uint i32m c)). exists (seq.set_nth next (s_mems s) i next).
    split; [eapply limits_update; [exact hit|reflexivity]|]. split.
    + eapply replace_memory; eassumption.
    + eapply r_grow_memory_success; [exact addr|exact hit| |exact grew].
      rewrite (page_count _ _ _ old). reflexivity.
  - exists (s_mems s). replace (upd_s_mem s (s_mems s)) with s by (destruct s; reflexivity).
    split; [reflexivity|]. split; [exact same|].
    eapply r_grow_memory_failure; [exact addr|exact hit|reflexivity].
Qed.

(* Count physical memories once. Linking another name for an existing
   memory does not reserve its pages again. *)
Fixpoint used (ms : list (nat * pages_type)) :=
  match ms with
  | [] => 0%N
  | (size,_) :: rest => (count_pages size + used rest)%N
  end.

Lemma page_delta ms i old pages new_size :
  nth_error ms i = Some (old,pages) ->
  (used (StoreViews.set ms i (new_size,pages)) + count_pages old =
   used ms + count_pages new_size)%N.
Proof.
  revert i. induction ms as [|[n data] ms ih]; intros [|i] hit; try discriminate.
  - injection hit as -> ->. cbn [used StoreViews.set]. lia.
  - cbn [used StoreViews.set]. now rewrite <- !N.add_assoc, (ih i hit).
Qed.

Lemma grow_budget st i pages size maximum c budget next value left :
  nth_error (memories st) i = Some (size,pages) ->
  grow_result st i pages size maximum c (budget - used (memories st))%N = (next,value,left) ->
  (used (memories st) <= budget)%N -> (used (memories next) + left = budget)%N.
Proof.
  intros hit step bound. unfold grow_result in step.
  destruct (_ && _)%bool eqn:ok; injection step as <- <- <-; [|lia].
  apply Bool.andb_true_iff in ok. destruct ok as [fits inside]. apply N.leb_le in inside.
  cbn [memories]. set (total := (count_pages size + Z.to_N (Wasm_int.Int32.unsigned c))%N).
  pose proof (page_delta _ _ _ _ (N.to_nat (total * page_size)) hit) as eq.
  assert (count_pages (N.to_nat (total * page_size)) = total) as pages_now.
  { unfold count_pages. rewrite N2Nat.id. apply N.div_mul. discriminate. }
  rewrite pages_now in eq. unfold total in *.
  change (Z.to_N (Wasm_int.Int32.unsigned c) <= budget - used (memories st))%N in inside.
  assert (forall used_now added old used_next cap : N,
    (used_next + old = used_now + (old + added))%N -> (added <= cap - used_now)%N ->
    (used_now <= cap)%N -> (used_next + (cap - used_now - added) = cap)%N) as sum by lia.
  eapply sum; [exact eq|exact inside|exact bound].
Qed.
