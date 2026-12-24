(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia ZArith.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func
  instantiation_properties interp_instantiate_sound.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding ModuleContext
  ModuleValidation ImportResolution SegmentPlacement OffsetEvaluation Instantiation.
Import ListNotations interpreter_func.EmptyHost.
Module R := ResourceAddresses.

(* Rattle stores the unsigned bits, even for floating-point globals.
   In particular no conversion through a real number may change a NaN. *)
Definition word (v : datatypes.value) :=
  match v with
  | VAL_int32 c => nat_of_int c
  | VAL_int64 c => Z.to_nat (Wasm_int.Int64.unsigned c)
  | VAL_float32 c => Z.to_nat (Integers.Int.unsigned (Floats.Float32.to_bits c))
  | VAL_float64 c => Z.to_nat (Integers.Int64.unsigned (Floats.Float.to_bits c))
  end.
Definition words (s : store_record) := map (fun g => word (g_val g)) (s_globals s).

Lemma literal32 raw :
  literal 65 raw mod 2 ^ 64 =
  nat_of_int (Wasm_int.Int32.repr (signed_value raw)).
Proof.
  rewrite <- literal_i32. symmetry. apply Nat.mod_small.
  unfold literal. destruct (signed_digits raw) as [p n].
  change (((p + 2 ^ 32 - n mod 2 ^ 32) mod 2 ^ 32) mod 2 ^ 64 < 2 ^ 32).
  eapply Nat.le_lt_trans; [apply Nat.mod_le|apply Nat.mod_upper_bound];
    apply Nat.pow_nonzero; discriminate.
Qed.

Lemma literal64 raw :
  literal 66 raw mod 2 ^ 64 =
  Z.to_nat (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr (signed_value raw))).
Proof.
  unfold literal, signed_value. destruct (signed_digits raw) as [p n].
  change (((p + 2 ^ 64 - n mod 2 ^ 64) mod 2 ^ 64) mod 2 ^ 64 =
    Z.to_nat (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr (Z.of_nat p - Z.of_nat n)))).
  assert (2 ^ 64 <> 0) as nz by (apply Nat.pow_nonzero; discriminate).
  rewrite Nat.mod_mod by assumption. rewrite Wasm_int.Int64.unsigned_repr_eq.
  apply Nat2Z.inj. rewrite difference_mod by (apply Nat.neq_0_lt_0; assumption).
  rewrite Z2Nat.id; [rewrite Nat2Z.inj_pow; reflexivity|].
  apply Z.mod_pos_bound. apply Z.gt_lt. exact Wasm_int.Int64.modulus_pos.
Qed.

Lemma little_bound bs : little (bytes bs) < 2 ^ (8 * length bs).
Proof.
  induction bs as [|b bs ih]; [apply Nat.lt_0_succ|].
  unfold bytes in *. cbn [map little length].
  assert (Byte.to_nat b < 256) by (destruct b; apply Nat.ltb_lt; reflexivity).
  rewrite Nat.mul_succ_r, Nat.pow_add_r. change (2 ^ 8) with 256. lia.
Qed.

Lemma float32 bs : length bs = 4 ->
  literal 67 (bytes bs) mod 2 ^ 64 =
  word (VAL_float32 (Floats.Float32.of_bits
    (Integers.Int.repr (Z.of_nat (little (bytes bs)))))).
Proof.
  intros len. pose proof (little_bound bs) as small. rewrite len in small. change (8 * 4) with 32 in small.
  cbn [word]. rewrite Floats.Float32.to_of_bits, Integers.Int.unsigned_repr_eq.
  change (little (bytes bs) mod 2 ^ 64 =
    Z.to_nat (Z.of_nat (little (bytes bs)) mod (Z.of_nat 2 ^ Z.of_nat 32))).
  rewrite <- Nat2Z.inj_pow, <- Nat2Z.inj_mod, Nat2Z.id.
  rewrite (Nat.mod_small _ _ small).
  apply Nat.mod_small. eapply Nat.lt_trans; [exact small|]. apply Nat.pow_lt_mono_r; lia.
Qed.

Lemma float64 bs :
  literal 68 (bytes bs) mod 2 ^ 64 =
  word (VAL_float64 (Floats.Float.of_bits
    (Integers.Int64.repr (Z.of_nat (little (bytes bs)))))).
Proof.
  cbn [word]. rewrite Floats.Float.to_of_bits, Integers.Int64.unsigned_repr_eq.
  change (little (bytes bs) mod 2 ^ 64 =
    Z.to_nat (Z.of_nat (little (bytes bs)) mod (Z.of_nat 2 ^ Z.of_nat 64))).
  now rewrite <- Nat2Z.inj_pow, <- Nat2Z.inj_mod, Nat2Z.id.
Qed.

(* Appending locals to Rattle's reference list cannot redirect a read
   which WasmCert resolved in the environment of imports. *)
Lemma read_word (s : store_record) env refs i v :
  map R.slot refs = inst_globs env ->
  sglob_val s env i = Some v ->
  exists a t w, nth_error refs i = Some (a,t,w) /\ nth_error (words s) a = Some (word v).
Proof.
  intros slots. unfold sglob_val, sglob, sglob_ind, words.
  rewrite <- slots. rewrite List.nth_error_map. destruct (nth_error refs i) as [[[a t] w]|]; [|discriminate].
  cbn [option_map option_bind R.slot fst].
  destruct (nth_error (s_globals s) a) eqn:hit; [|discriminate].
  intros [= <-]. exists a,t,w. now rewrite List.nth_error_map, hit.
Qed.

Lemma offsets_match s inst refs :
  map R.slot refs = inst_globs inst -> globals_match s inst refs (words s).
Proof.
  intros slots i c read.
  destruct (read_word _ _ _ _ _ slots read) as [a [t [w [at_i at_a]]]].
  exists a,t,w,(word (VAL_int32 c)). repeat split; try assumption.
  apply Nat.mod_small. unfold word, nat_of_int.
  apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow, Z2Nat.id.
  - exact (proj2 (Wasm_int.Int32.unsigned_range c)).
  - exact (proj1 (Wasm_int.Int32.unsigned_range c)).
Qed.

Lemma evaluate s env refs gs t w op raw g v :
  map R.slot refs = inst_globs env ->
  ModuleContext.corresponds gs (t,w,op,raw) g ->
  interp_get_v s env (modglob_init g) = Some v ->
  forall extra, value (refs ++ extra) (words s) op raw = Some (word v).
Proof.
  intros slots [same [kind [_ [[ins [code leaf]] _]]]]. rewrite code.
  rewrite <- same. inversion leaf; subst; try lia.
  all: try match goal with
    | H : access_at _ _ |- _ => apply row_range in H; lia
    | H : numeric _ _ |- _ => apply row_range in H; lia
    end.
  - match goal with H : row _ _ _ _ |- _ =>
      destruct H as [pair|[pair|[pair|[pair|[pair|[]]]]]]; inversion pair; subst; try lia end.
    intros got extra. apply interp_get_v_sglob in got.
    destruct (read_word _ _ _ _ _ slots got) as [a [tag [write [at_i at_a]]]].
    unfold value, field_at in *. cbn [cond eqb Nat.eqb].
    rewrite H, nth_error_app1, at_i; [exact at_a|apply nth_error_Some; congruence].
  all: intros got extra; match type of got with
    | interp_get_v _ _ [BI_const ?x] = _ => change (Some x = Some v) in got end.
  all: injection got as <-; cbn [value eqb Nat.eqb cond]; apply f_equal.
  - apply literal32.
  - apply literal64.
  - apply float32. assumption.
  - apply float64.
Qed.

Lemma evaluate_all s env refs gs defs globals vs :
  map R.slot refs = inst_globs env ->
  Forall2 (ModuleContext.corresponds gs) defs globals ->
  list_extra.those (seq.map (fun g => interp_get_v s env (modglob_init g)) globals) = Some vs ->
  forall extra i, exists new,
    R.globals value (refs ++ extra) (words s) i defs = Some (new, map word vs).
Proof.
  intros slots matched. rewrite <- list_extra.those_those0.
  revert vs. induction matched as [|[[[t w] op] raw] g ds rest first _ ih]; intros vs.
  - intros [= <-] extra i. now exists nil.
  - cbn [seq.map list_extra.those0].
    destruct (interp_get_v s env (modglob_init g)) as [v|] eqn:got; [|discriminate].
    destruct (list_extra.those0 (seq.map (fun g => interp_get_v s env (modglob_init g)) rest))
      as [tail|]; [|discriminate].
    intros [= <-] extra i. cbn [R.globals fst snd].
    rewrite (evaluate _ _ _ _ _ _ _ _ _ _ slots first got), <- app_assoc.
    destruct (ih _ eq_refl (extra ++ [(i,t,w)]) (i+1)) as [new next].
    rewrite next. now exists ((i,t,w) :: new).
Qed.

Lemma global_words (gs : list module_glob) vs :
  length vs = length gs ->
  map (fun '(g,v) => word v) (combine gs vs) = map word vs.
Proof.
  revert vs. induction gs; intros [|v vs] len; try discriminate; [reflexivity|].
  injection len as len. cbn. now rewrite IHgs.
Qed.

Definition initial_bytes m := repeat 0 (65536 * N.to_nat (lim_min m)).
Definition initial_slots t :=
  repeat (None : option datatypes.funcaddr) (N.to_nat (lim_min (tt_limits (modtab_type t)))).
Definition buffers (s : store_record) := map (fun mem => map octet (contents mem)) (s_mems s).
Definition tables (s : store_record) := map table_data (s_tables s).

(* Allocation only appends resources. Imported aliases still see the
   previous contents until the segment writes take place. *)
Lemma allocation s m vs values next inst exps :
  length values = length (mod_globals m) ->
  interp_alloc_module host_function_eqType s m vs values = (next,inst,exps) ->
  words next = words s ++ map word values /\
  buffers next = buffers s ++ map initial_bytes (mod_mems m) /\
  tables next = tables s ++ map initial_slots (mod_tables m).
Proof.
  intros len alloc. unfold interp_alloc_module in alloc.
  repeat match type of alloc with
    context [let '(_,_) := ?p in _] => destruct p eqn:?
  end.
  injection alloc as <- <- <-.
  match goal with
  | f : alloc_funcs _ _ _ _ = _, t : alloc_tabs _ _ _ = _,
    m : alloc_mems _ _ _ = _, g : alloc_globs _ _ _ _ = _ |- _ =>
    apply alloc_func_gen_index in f as [_ [_ [tf [mf gf]]]];
    apply alloc_tab_gen_index in t as [_ [tt [_ [mt gt]]]];
    apply alloc_mem_gen_index in m as [_ [mm [_ [tm gm]]]];
    apply alloc_glob_gen_index in g as [_ [gg [_ [tg mg]]]]; [|exact len]
  end.
  unfold words, buffers, tables.
  rewrite gg, <- gm, <- gt, <- gf, <- mg, mm, <- mt, <- mf, <- tg, <- tm, tt, <- tf.
  rewrite !map_app, !map_map.
  split.
  - f_equal. rewrite <- (global_words (mod_globals m) values len).
    apply map_ext. intros [[ty code] v]. reflexivity.
  - split; f_equal; apply map_ext.
    + intros [lo hi]. apply zero_memory.
    + intros [[[lo hi] k]]. cbn [modtab_type tt_limits table_data initial_slots lim_min].
      now rewrite properties.nat_bin.
Qed.

Definition imports vs := map (fun '(Mk_globalidx i) => i) (ext_globs vs).

Theorem initialized_globals s m vs values allocated inst exps refs gs defs :
  map R.slot refs = imports vs ->
  Forall2 (ModuleContext.corresponds gs) defs (mod_globals m) ->
  initial_globals s m vs = Some values ->
  interp_alloc_module host_function_eqType s m vs values = (allocated,inst,exps) ->
  exists new xs,
    R.globals value refs (words s) (length (words s)) defs = Some (new,xs) /\
    words allocated = words s ++ xs /\
    map R.slot (refs ++ new) = inst_globs inst /\
    globals_match allocated inst (refs ++ new) (words s ++ xs).
Proof.
  intros slots matched got alloc.
  unfold initial_globals in got.
  pose proof (properties.those_length got) as len.
  rewrite seq.size_map in len. symmetry in len.
  destruct (evaluate_all s (Build_instance nil nil nil nil (imports vs))
    refs _ _ _ _ slots matched got nil (length (words s))) as [new ok].
  rewrite app_nil_r in ok.
  pose proof (proj1 (allocation _ _ _ _ _ _ _ len alloc)) as store.
  pose proof (paired_length _ _ _ matched) as count.
  assert (length (words s) = length (s_globals s)) as size by apply map_length.
  pose proof (R.allocated_globals _ _ _ _ _ _ _ alloc _ _ _ _ _ _ slots size count
    (eq_trans len (eq_sym count)) ok) as indices.
  exists new, (map word values). repeat split; try assumption.
  rewrite <- store. now apply offsets_match.
Qed.
