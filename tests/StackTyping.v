(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte NArith PeanoNat.
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Wasm Require properties.
From Wasm Require Import datatypes operations typing type_checker
  binary_format_parser type_checker_reflects_typing typing_inversion.

Definition decode (n : nat) :=
  match Byte.of_nat n with
  | Some b => run_parse_be [:: b]
  | None => None
  end.

Definition tag (t : value_type) :=
  match t with T_i32 => 127 | T_i64 => 126 | T_f32 => 125 | T_f64 => 124 end.

Definition signature (top : value_type) (next : option value_type) (out : value_type) :=
  (tag top, match next with Some t => tag t | None => 64 end, tag out).

Definition operands (top : value_type) (next : option value_type) :=
  match next with Some t => [:: t; top] | None => [:: top] end.

(* Only the current control frame is visible. Its top operand comes first.
   Tag 0 is an unknown operand. Tag 64 means no operand is requested. *)
Definition aux_tag (a : checker_type_aux) :=
  match a with CTA_any => 0 | CTA_some t => tag t end.

Definition active := option (bool * seq nat).

Definition frame_view (st : checker_type) : active :=
  match st with
  | CT_type ts => Some (false, rev (map tag ts))
  | CT_top_type ts => Some (true, rev (map aux_tag ts))
  | CT_bot => None
  end.

Lemma frame_view_injective : injective frame_view.
Proof.
  have types : injective tag by move=> [] [].
  have operands : injective aux_tag by move=> [|[]] [|[]].
  move=> [xs|xs|] [ys|ys|] //= [eq].
  - by congr CT_top_type; apply: (inj_map operands); apply: (can_inj revK).
  - by congr CT_type; apply: (inj_map types); apply: (can_inj revK).
Qed.

Definition frame_pop (st : active) (want : nat) :=
  if want == 64 then st else
  match st with
  | None => None
  | Some (dead, [::]) => if dead then st else None
  | Some (dead, t :: ts) =>
      if (t == 0) || (want == 0) || (want == t) then Some (dead, ts) else None
  end.

Lemma suffix_last xs ys x y :
  ct_suffix (rcons xs x) (rcons ys y) = (ct_compat x y && ct_suffix xs ys).
Proof.
  by apply/idP/andP; move/ct_suffix_rcons.
Qed.

Lemma compatible x y :
  ct_compat x y = ((aux_tag y == 0) || (aux_tag x == 0) || (aux_tag x == aux_tag y)).
Proof. by case: x=> [|[]]; case: y=> [|[]]. Qed.

Lemma compat_sym x t : ct_compat x t = ct_compat t x.
Proof. by apply/idP/idP; apply ct_compat_symmetry. Qed.

Lemma take_prefix A (xs : seq A) x : take (size xs) (rcons xs x) = xs.
Proof. by rewrite -cats1 take_size_cat. Qed.

Lemma pop_one st t :
  frame_view (consume st [:: t]) = frame_pop (frame_view st) (aux_tag t).
Proof.
  have nonempty : (aux_tag t == 64) = false by case: t=> [|[]].
  rewrite /frame_pop nonempty. clear nonempty. case: st=> [ts|ts|] //.
  - case/lastP: ts=> [|xs x]; first by rewrite CT_top_empty_consume.
    rewrite /consume -[[:: t]]/(rcons nil t) !suffix_last ct_suffix_empty.
    rewrite size_rcons subn1 /= take_prefix.
    rewrite map_rcons rev_rcons -compatible andbT.
    rewrite (compat_sym x t). by case: (ct_compat t x).
  - case/lastP: ts=> [|xs x] //.
    rewrite /consume /to_ct_list map_rcons -[[:: t]]/(rcons nil t) suffix_last ct_suffix_empty.
    rewrite size_rcons subn1 /= take_prefix.
    rewrite map_rcons rev_rcons andbT. by case: t=> [|[]]; case: x.
Qed.

(* WasmCert consumes the whole suffix at once. Peeling off the last
   argument first costs one pop even when the frame is polymorphic. *)
Lemma consume_last st args t :
  consume st (rcons args t) = consume (consume st [:: t]) args.
Proof.
  case: st=> [ts|ts|] //.
  - case/lastP: ts=> [|xs x]; first by rewrite !CT_top_empty_consume.
    rewrite /consume -[[:: t]]/(rcons nil t) !suffix_last ct_suffix_empty.
    rewrite !size_rcons subSS subn1 /= take_prefix andbT.
    rewrite (compat_sym x t). case: (ct_compat t x)=> //=.
    by rewrite -cats1 takel_cat // leq_subr.
  - case/lastP: ts=> [|xs x].
    + rewrite /consume /ct_suffix size_rcons //.
    rewrite /consume /to_ct_list map_rcons -[[:: t]]/(rcons nil t) !suffix_last ct_suffix_empty.
    rewrite !size_rcons subSS subn1 /= take_prefix andbT.
    case: (ct_compat t (CTA_some x))=> //=.
    by rewrite -cats1 takel_cat // leq_subr.
Qed.

Definition frame_push (st : active) (out : nat) :=
  match st with
  | None => None
  | Some (dead, ts) => Some (dead, if out == 64 then ts else out :: ts)
  end.

Definition frame_update st (row : nat * nat * nat) :=
  let '(top, next, out) := row in
  frame_push (frame_pop (frame_pop st top) next) out.

Lemma push_one st out :
  frame_view (produce st (CT_type [:: out])) = frame_push (frame_view st) (tag out).
Proof.
  have nonempty : (tag out == 64) = false by case: out.
  by case: st=> [ts|ts|] //=; rewrite nonempty cats1 map_rcons rev_rcons.
Qed.

Lemma arguments_frame st args :
  frame_view (consume st (to_ct_list args)) =
  foldl frame_pop (frame_view st) (rev (map tag args)).
Proof.
  move: st. elim/last_ind: args=> [|args t ih] st; first by rewrite consume_empty.
  by rewrite /to_ct_list !map_rcons rev_rcons consume_last -/(to_ct_list args) ih pop_one.
Qed.

Definition result_tag (ts : seq value_type) := if ts is t :: _ then tag t else 64.

Definition frame_signature st args results :=
  frame_push (foldl frame_pop st (rev (map tag args))) (result_tag results).

(* WasmCert also represents signatures with multiple results. The general
   update specializes to frame_signature at Core 1.0 arities. *)
Definition apply_types st args rs :=
  foldl frame_push (foldl frame_pop st (rev (map tag args))) (map tag rs).

Lemma results_frame st rs :
  frame_view (produce st (CT_type rs)) = foldl frame_push (frame_view st) (map tag rs).
Proof.
  elim/last_ind: rs=> [|rs t ih]; first by rewrite produce_empty.
  rewrite map_rcons foldl_rcons -ih -push_one. clear ih.
  by case: st=> [ts|ts|] //=; rewrite /to_ct_list -cats1 ?map_cat catA.
Qed.

Theorem apply_frame st args rs :
  frame_view (type_update st (to_ct_list args) (CT_type rs)) =
  apply_types (frame_view st) args rs.
Proof. by rewrite /type_update results_frame arguments_frame. Qed.

Lemma single_frame st args rs :
  size rs <= 1 -> apply_types st args rs = frame_signature st args rs.
Proof.
  rewrite /apply_types /frame_signature. case: rs=> [|t [|u us]] //=.
  by case: (foldl _ _ _)=> [[dead ts]|].
Qed.

Theorem signature_frame st args results :
  size results <= 1 ->
  frame_view (type_update st (to_ct_list args) (CT_type results)) =
  frame_signature (frame_view st) args results.
Proof. by move=> arity; rewrite apply_frame single_frame. Qed.

Lemma update_frame st top next out :
  frame_view (type_update st (to_ct_list (operands top next)) (CT_type [:: out])) =
  frame_update (frame_view st) (signature top next out).
Proof. rewrite signature_frame //. by case: next. Qed.

Definition frame_close st result :=
  match frame_pop st result with
  | Some (_, [::]) => true
  | _ => false
  end.

(* Core 1.0 blocks return either no value or one value. A polymorphic
   frame may supply a missing result but cannot hide leftover operands. *)
Theorem ends_frame st (result : option value_type) :
  c_types_agree st (if result is Some t then [:: t] else nil) =
  frame_close (frame_view st) (if result is Some t then tag t else 64).
Proof.
  case: result=> [t|]; last first.
  - case: st=> [ts|ts|] //; case/lastP: ts=> [|xs x] //;
      rewrite /frame_close /frame_pop /frame_view map_rcons rev_rcons eqxx;
      by rewrite /c_types_agree /ct_suffix ?size_rcons //=; case: xs.
  have nonempty : (tag t == 64) = false by case: t.
  rewrite /frame_close /frame_pop nonempty. clear nonempty.
  case: st=> [ts|ts|] //; case/lastP: ts=> [|xs x] //.
  - rewrite /frame_view map_rcons rev_rcons /c_types_agree /to_ct_list.
    rewrite -[[:: t]]/(rcons nil t) map_rcons suffix_last /=.
    case/lastP: xs=> [|ys y].
    + by case: x=> [|[]]; case: t.
    rewrite map_rcons rev_rcons /ct_suffix size_rcons.
    by case: x=> [|[]]; case: t.
  - rewrite /frame_view map_rcons rev_rcons /c_types_agree.
    rewrite -[[:: t]]/(rcons nil t) eqseq_rcons.
    case/lastP: xs=> [|ys y].
    + by case: x; case: t.
    rewrite map_rcons rev_rcons.
    by case: x; case: t; case: ys.
Qed.

(* The split is forced on every accepted stack, including the empty prefix. *)
Definition exact (parsed : option basic_instruction) (row : nat * nat * nat) :=
  exists i top next out,
    parsed = Some i /\ row = signature top next out /\
    (forall C st, frame_view (check_single C st i) = frame_update (frame_view st) row) /\
    (forall C ts us, be_typing C [:: i] (Tf ts us) <->
      exists prefix, ts = prefix ++ operands top next /\ us = prefix ++ [:: out]).

Lemma update_typing C i inputs outputs :
  (forall ts, check_single C (CT_type ts) i =
    type_update (CT_type ts) (to_ct_list inputs) (CT_type outputs)) ->
  forall ts us, be_typing C [:: i] (Tf ts us) <->
    exists prefix, ts = prefix ++ inputs /\ us = prefix ++ outputs.
Proof.
  move=> H ts us. split.
  - move/b_e_type_checker_reflects_typing=> checked.
    change (is_true (c_types_agree (check_single C (CT_type ts) i) us)) in checked.
    rewrite H in checked. move/type_update_type_agree: checked => [prefix [/eqP -> ->]].
    by exists prefix.
  - move=> [prefix [-> ->]]. apply bet_weakening.
    apply/b_e_type_checker_reflects_typing.
    change (c_types_agree (check_single C (CT_type inputs) i) outputs).
    by rewrite H /type_update /consume ct_suffix_self size_ct_list subnn take0 /= eqxx.
Qed.

Lemma numeric i top next out :
  (forall C st, check_single C st i =
    type_update st (to_ct_list (operands top next)) (CT_type [:: out])) ->
  exact (Some i) (signature top next out).
Proof.
  move=> H. exists i, top, next, out. split=> //; split=> //.
  split.
  - move=> C st. by rewrite H update_frame.
  - move=> C. by apply update_typing.
Qed.

(* Parse one zero literal per opcode. The typing rule covers every value. *)
Definition constants := [::
  [:: x41; x00]; [:: x42; x00];
  [:: x43; x00; x00; x00; x00];
  [:: x44; x00; x00; x00; x00; x00; x00; x00; x00]
].

Definition constant_effect bs :=
  match run_parse_be bs with
  | Some (BI_const v) => (64, 64, tag (typeof v))
  | _ => (0, 0, 0)
  end.

Theorem constant_typing C v ts us :
  be_typing C [:: BI_const v] (Tf ts us) <-> us = ts ++ [:: typeof v].
Proof.
  have rule := update_typing C (BI_const v) [::] [:: typeof v] (fun _ => erefl).
  rewrite rule. split.
  - by move=> [prefix [-> ->]]; rewrite cats0.
  - by move=> ->; exists ts; rewrite cats0.
Qed.

Theorem constant_frame C st v :
  frame_view (check_single C st (BI_const v)) =
  frame_update (frame_view st) (64, 64, tag (typeof v)).
Proof.
  have rule : check_single C st (BI_const v) = type_update st nil (CT_type [:: typeof v]).
  { by case: st. }
  by rewrite rule /type_update consume_empty push_one.
Qed.

(* Decode every one-byte numeric operator in Core 1.0, in byte order. *)
Definition instructions := List.map decode (List.seq 69 123).
Definition effect (parsed : option basic_instruction) :=
  match parsed with
  | Some (BI_testop t _) => signature t None T_i32
  | Some (BI_relop t _) => signature t (Some t) T_i32
  | Some (BI_binop t _) => signature t (Some t) t
  | Some (BI_unop t _) => signature t None t
  | Some (BI_cvtop t _ s _) => signature s None t
  | _ => (0,0,0)
  end.

(* Each parsed constructor must actually check as the proposed stack update. *)
Theorem verified : Forall2 exact instructions (List.map effect instructions).
Proof.
  let decoded := eval vm_compute in instructions in
  change (Forall2 exact decoded (List.map effect decoded)).
  repeat (apply Forall2_cons; [apply numeric; move=> C [ts|ts|]; reflexivity | ]).
  apply Forall2_nil.
Qed.
Print Assumptions verified.

(* Section 5.4.4. Keep the Core constructors separate from the experimental
   parser. The last three stores must take an i64, even for narrow writes. *)
Definition access := alignment_exponent -> static_offset -> basic_instruction.
Definition accesses : seq access := [::
  BI_load T_i32 None; BI_load T_i64 None; BI_load T_f32 None; BI_load T_f64 None;
  BI_load T_i32 (Some (Tp_i8, SX_S)); BI_load T_i32 (Some (Tp_i8, SX_U));
  BI_load T_i32 (Some (Tp_i16, SX_S)); BI_load T_i32 (Some (Tp_i16, SX_U));
  BI_load T_i64 (Some (Tp_i8, SX_S)); BI_load T_i64 (Some (Tp_i8, SX_U));
  BI_load T_i64 (Some (Tp_i16, SX_S)); BI_load T_i64 (Some (Tp_i16, SX_U));
  BI_load T_i64 (Some (Tp_i32, SX_S)); BI_load T_i64 (Some (Tp_i32, SX_U));
  BI_store T_i32 None; BI_store T_i64 None; BI_store T_f32 None; BI_store T_f64 None;
  BI_store T_i32 (Some Tp_i8); BI_store T_i32 (Some Tp_i16);
  BI_store T_i64 (Some Tp_i8); BI_store T_i64 (Some Tp_i16); BI_store T_i64 (Some Tp_i32)
].

Example parsed_accesses :
  List.map (fun op => match Byte.of_nat op with
                      | Some b => run_parse_be [:: b; x00; x00]
                      | None => None end) (List.seq 40 23) =
  List.map (fun f : access => Some (f N0 N0)) (take 20 accesses) ++
  [:: Some (BI_store T_i32 (Some Tp_i8) N0 N0);
      Some (BI_store T_i32 (Some Tp_i16) N0 N0);
      Some (BI_store T_i32 (Some Tp_i32) N0 N0)].
Proof. vm_compute. reflexivity. Qed.

Definition limit t p := Nat.log2 (match p with
  | Some packed => tp_length packed | None => t_length t end).

Definition shape (f : access) :=
  match f N0 N0 with
  | BI_load t p _ _ => (limit t (option_projl p), [:: T_i32], [:: t])
  | BI_store t p _ _ => (limit t p, [:: T_i32; t], [::])
  | _ => (0, [::], [::])
  end.

Definition memory_row f :=
  match shape f with
  | (n, [:: addr], [:: out]) => (n, signature addr None out)
  | (n, [:: addr; t], [::]) => (n, (tag t, tag addr, 64))
  | _ => (0, (0, 0, 0))
  end.

Lemma alignment a n :
  (Nat.pow 2 a <= Nat.pow 2 n) = (a <= n).
Proof.
  apply/idP/idP; move/leP=> H; apply/leP.
  - by apply (proj2 (Nat.pow_le_mono_r_iff 2 a n (Nat.lt_succ_diag_r 1))).
  - by apply Nat.pow_le_mono_r.
Qed.

Definition permitted C (valid : bool) := (tc_memory C != nil) && valid.

Definition memory_rule C i valid inputs outputs :=
  forall ts us, be_typing C [:: i] (Tf ts us) <->
    permitted C valid /\ exists prefix, ts = prefix ++ inputs /\ us = prefix ++ outputs.

Lemma memory_update C i valid inputs outputs :
  (forall ts, check_single C (CT_type ts) i =
    if permitted C valid
    then type_update (CT_type ts) (to_ct_list inputs) (CT_type outputs)
    else CT_bot) ->
  memory_rule C i valid inputs outputs.
Proof.
  move=> H ts us. case P: (permitted C valid); rewrite P in H.
  - rewrite (update_typing _ _ _ _ H). by split=> [h|[_ h]].
  - split; last by move=> [bad _].
    move/b_e_type_checker_reflects_typing=> checked.
    change (is_true (c_types_agree (check_single C (CT_type ts) i) us)) in checked.
    by rewrite H in checked.
Qed.

Definition access_rule (f : access) :=
  let '(n, inputs, outputs) := shape f in
  forall C a off, memory_rule C (f a off) (nat_of_bin a <= n) inputs outputs.

Theorem verified_accesses : Forall access_rule accesses.
Proof.
  repeat apply Forall_cons; last apply Forall_nil.
  all: rewrite /access_rule /shape /=; move=> C a off; apply memory_update; intros;
    rewrite /permitted /= -(alignment (nat_of_bin a)) ?andbT; reflexivity.
Qed.

Example size_and_grow :
  run_parse_be [:: x3f; x00] = Some BI_current_memory /\
  run_parse_be [:: x40; x00] = Some BI_grow_memory /\
  forall C, memory_rule C BI_current_memory true [::] [:: T_i32] /\
            memory_rule C BI_grow_memory true [:: T_i32] [:: T_i32].
Proof.
  split; first by vm_compute. split; first by vm_compute.
  move=> C. split; apply memory_update; move=> ts; by rewrite /permitted andbT.
Qed.
Print Assumptions verified_accesses.

(* The pinned parser accepts zero padded to six bytes as well as the
   legal five. Typing starts from the decoded index in both examples. *)
Example parsed_stack_ops :
  List.map run_parse_be [:: [:: x1a]; [:: x1b]; [:: x20; x00]; [:: x21; x00];
    [:: x22; x00]; [:: x23; x00]; [:: x24; x00];
    [:: x20; x80; x80; x80; x80; x00]; [:: x20; x80; x80; x80; x80; x80; x00]] =
  List.map (@Some basic_instruction) [:: BI_drop; BI_select; BI_get_local 0;
    BI_set_local 0; BI_tee_local 0; BI_get_global 0; BI_set_global 0;
    BI_get_local 0; BI_get_local 0].
Proof. vm_compute. reflexivity. Qed.

Theorem drop_rule C ts us :
  be_typing C [:: BI_drop] (Tf ts us) <-> exists t, ts = us ++ [:: t].
Proof.
  split; first by apply Drop_typing.
  move=> [t ->]. rewrite -[us in Tf _ us]cats0.
  by apply bet_weakening, bet_drop.
Qed.

Lemma drop_frame C st :
  frame_view (check_single C st BI_drop) = frame_pop (frame_view st) 0.
Proof.
  have drop : check_single C st BI_drop = consume st [:: CTA_any].
  { by case: st=> //= ts; rewrite /type_update produce_empty. }
  by rewrite drop pop_one.
Qed.

(* Select reads the type of the first candidate before popping it.
   An absent or unknown candidate can take the other candidate's type. *)
Definition actual (st : active) want :=
  if st is Some (_, t :: _) then (if (want == 64) || (t == 0) then want else t) else want.

Definition frame_select st :=
  let a := frame_pop st 127 in
  let t := actual a 0 in
  let b := frame_pop a 0 in
  frame_push (frame_pop b t) (actual b t).

Lemma nth_suffix A (xs ys : seq A) n :
  List.nth_error (xs ++ ys) (size xs + n) = List.nth_error ys n.
Proof.
  rewrite List.nth_error_app2; last first.
  { by rewrite properties.length_is_size; apply/leP; exact: leq_addr. }
  by rewrite properties.length_is_size minusE addKn.
Qed.

(* WasmCert indexes from the bottom. In a live frame it checks the
   candidates for equality and keeps the lower one. *)
Lemma live_select xs x y c :
  let ts := xs ++ [:: x; y; c] in
  frame_view (type_update_select (CT_type ts)) =
  frame_select (frame_view (CT_type ts)).
Proof.
  move=> ts. rewrite /ts /type_update_select properties.length_is_size size_cat.
  rewrite ![size [:: _; _; _]]/= leq_addl -!addnBA // !nth_suffix.
  rewrite -[[:: CTA_any; CTA_some T_i32]]/(rcons [:: CTA_any] (CTA_some T_i32)) consume_last.
  have split st : frame_view (if (Some y == Some x) then st else CT_bot) =
        (if Some y == Some x then frame_view st else None) by case: (_ == _).
  rewrite andTb split !pop_one /frame_view map_cat rev_cat.
  by clear split ts; case: c; case: x; case: y.
Qed.

Lemma select_result st ts x y :
  frame_view (produce st (select_return_top ts y x)) =
  if frame_view st is Some _ then frame_view (select_return_top ts y x) else None.
Proof.
  by rewrite /select_return_top; case: st; case: x=> [|x']; case: y=> [|y'];
    try case: (_ == _).
Qed.

(* With a polymorphic prefix the two candidates need only be
   compatible. Check every possible tag above an arbitrary prefix. *)
Lemma poly_select xs x y c :
  let ts := xs ++ [:: x; y; c] in
  frame_view (type_update_select (CT_top_type ts)) =
  frame_select (frame_view (CT_top_type ts)).
Proof.
  move=> ts. rewrite /ts /type_update_select properties.length_is_size size_cat.
  rewrite ![size [:: _; _; _]]/= -!addnBA // !nth_suffix !addnS.
  rewrite /type_update select_result.
  rewrite -[[:: CTA_any; CTA_any; CTA_some T_i32]]/(rcons (rcons [:: CTA_any] CTA_any) (CTA_some T_i32)).
  rewrite !consume_last !pop_one /frame_view map_cat rev_cat.
  rewrite /select_return_top properties.length_is_size size_cat /= addnK take_size_cat //.
  clear ts. case: c=> [|[]]; case: x=> [|[]]; case: y=> [|[]] //=;
    by rewrite map_cat rev_cat.
Qed.

Theorem select_frame st :
  frame_view (type_update_select st) = frame_select (frame_view st).
Proof.
  case: st=> [ts|ts|] //.
  - case/lastP: ts=> [|ts c] //.
    case/lastP: ts=> [|ts y]; first by case: c=> [|[]].
    case/lastP: ts=> [|xs x]; first by case: c=> [|[]]; case: y=> [|[]].
    by rewrite -!cats1 -!catA; apply: poly_select.
  - case/lastP: ts=> [|ts c] //.
    case/lastP: ts=> [|ts y]; first by case: c.
    case/lastP: ts=> [|xs x]; first by case: c; case: y.
    by rewrite -!cats1 -!catA; apply: live_select.
Qed.

Theorem select_rule C ts us :
  be_typing C [:: BI_select] (Tf ts us) <->
    exists prefix t, ts = prefix ++ [:: t; t; T_i32] /\ us = prefix ++ [:: t].
Proof.
  split; first by apply Select_typing.
  move=> [prefix [t [-> ->]]]. by apply bet_weakening, bet_select.
Qed.

Lemma in_bounds A (xs : seq A) i x : List.nth_error xs i = Some x -> i < length xs.
Proof. move=> hit. apply/ltP. by rewrite -List.nth_error_Some hit. Qed.

Theorem local_get C i ts us :
  be_typing C [:: BI_get_local i] (Tf ts us) <->
  exists t, List.nth_error (tc_local C) i = Some t /\ us = ts ++ [:: t].
Proof.
  split.
  - move/Get_local_typing=> [t [hit [same _]]]. by exists t.
  - move=> [t [hit ->]]. rewrite -[ts in Tf ts _]cats0.
    apply bet_weakening, bet_get_local=> //. by eapply in_bounds; eauto.
Qed.

Theorem local_set C i ts us :
  be_typing C [:: BI_set_local i] (Tf ts us) <->
  exists t, List.nth_error (tc_local C) i = Some t /\ ts = us ++ [:: t].
Proof.
  split.
  - move/Set_local_typing=> [t [hit [same _]]]. by exists t.
  - move=> [t [hit ->]]. rewrite -[us in Tf _ us]cats0.
    apply bet_weakening, bet_set_local=> //. by eapply in_bounds; eauto.
Qed.

Theorem local_tee C i ts us :
  be_typing C [:: BI_tee_local i] (Tf ts us) <->
  exists prefix t, List.nth_error (tc_local C) i = Some t /\ ts = prefix ++ [:: t] /\ us = ts.
Proof.
  split.
  - move/Tee_local_typing=> [p [t [same [stack [_ hit]]]]]. by exists p, t.
  - move=> [p [t [hit [stack ->]]]]. rewrite stack.
    apply bet_weakening, bet_tee_local=> //. by eapply in_bounds; eauto.
Qed.

Theorem global_get C i ts us :
  be_typing C [:: BI_get_global i] (Tf ts us) <->
  exists g, List.nth_error (tc_global C) i = Some g /\ us = ts ++ [:: tg_t g].
Proof.
  split.
  - move/Get_global_typing=> [t [hit [same _]]].
    case E: (List.nth_error _ _) hit=> [g|] //= [eq]. by exists g; rewrite eq.
  - move=> [g [hit ->]]. rewrite -[ts in Tf ts _]cats0.
    apply bet_weakening, bet_get_global; last by rewrite hit.
    by eapply in_bounds; eauto.
Qed.

Theorem global_set C i ts us :
  be_typing C [:: BI_set_global i] (Tf ts us) <->
  exists g, List.nth_error (tc_global C) i = Some g /\ is_mut g /\ ts = us ++ [:: tg_t g].
Proof.
  split.
  - move/Set_global_typing=> [g [t [hit [<- [mut [same _]]]]]]. by exists g.
  - move=> [g [hit [mut ->]]]. rewrite -[us in Tf _ us]cats0.
    apply bet_weakening. apply (@bet_set_global C i g (tg_t g))=> //. by eapply in_bounds; eauto.
Qed.

(* Calls consume the declared parameters. Only the indirect form also
   consumes a table selector, above every argument. *)
Example parsed_calls :
  run_parse_be [:: x10; x00] = Some (BI_call 0) /\
  run_parse_be [:: x11; x00; x00] = Some (BI_call_indirect 0) /\
  run_parse_be [:: x11; x80; x80; x80; x80; x00; x00] = Some (BI_call_indirect 0) /\
  run_parse_be [:: x11; x80; x80; x80; x80; x80; x00; x00] = Some (BI_call_indirect 0) /\
  run_parse_be [:: x11; x00; x01] = None.
Proof. vm_compute. repeat split. Qed.

Theorem direct_call C i ts us :
  be_typing C [:: BI_call i] (Tf ts us) <->
  exists prefix args results,
    List.nth_error (tc_func_t C) i = Some (Tf args results) /\
    ts = prefix ++ args /\ us = prefix ++ results.
Proof.
  split.
  - move/Call_typing=> [p [a [r [_ rest]]]]. by exists p, a, r.
  - move=> [p [a [r [hit [-> ->]]]]].
    apply bet_weakening, bet_call=> //. by eapply in_bounds; eauto.
Qed.

Theorem indirect_call C i ts us :
  be_typing C [:: BI_call_indirect i] (Tf ts us) <->
  exists prefix args results,
    tc_table C <> nil /\ List.nth_error (tc_types_t C) i = Some (Tf args results) /\
    ts = prefix ++ args ++ [:: T_i32] /\ us = prefix ++ results.
Proof.
  split.
  - move/Call_indirect_typing=> [a [r [p [table [_ rest]]]]]. by exists p, a, r.
  - move=> [p [a [r [table [hit [-> ->]]]]]].
    apply bet_weakening, bet_call_indirect=> //. by eapply in_bounds; eauto.
Qed.

(* For indirect calls the i32 selector is consumed before any arguments.
   An absent table or out-of-range index rejects even in unreachable code. *)
Definition call_target C (indirect : bool) i :=
  if indirect then
    if 1 <= length (tc_table C) then List.nth_error (tc_types_t C) i else None
  else List.nth_error (tc_func_t C) i.

Theorem call_frame C indirect i st :
  let target := call_target C indirect i in
  (forall args rs, target = Some (Tf args rs) -> size rs <= 1) ->
  frame_view (check_single C st (if indirect then BI_call_indirect i else BI_call i)) =
  match target with
  | Some (Tf args rs) =>
      frame_signature (frame_view st) (if indirect then args ++ [:: T_i32] else args) rs
  | None => None
  end.
Proof.
  have rule :
    check_single C st (if indirect then BI_call_indirect i else BI_call i) =
    match call_target C indirect i with
    | Some (Tf args rs) =>
        type_update st (to_ct_list (if indirect then args ++ [:: T_i32] else args)) (CT_type rs)
    | None => CT_bot
    end.
  { rewrite /call_target. case: indirect=> /=.
    - case T: (1 <= length (tc_table C)); last by case: st.
      case E: (List.nth_error _ i)=> [[args rs]|].
      + have ok := in_bounds _ _ _ _ E.
        by rewrite ok; case: st.
      + by rewrite /=; case: (_ < _); case: st.
    - case E: (List.nth_error _ i)=> [[args rs]|].
      + have ok := in_bounds _ _ _ _ E.
        by rewrite ok; case: st.
      + by case: (_ < _); case: st. }
  rewrite rule. case: (call_target _ _ _)=> [[args rs]|] //= arity.
  by rewrite signature_frame //; apply arity with args.
Qed.

(* Only br_if has a fallthrough. It pushes the declared label type
   back after consuming it, even if the operand was unknown. *)
Definition frame_branch st (selector conditional : bool) (t : nat) :=
  let rest := frame_pop (frame_pop st (if selector then 127 else 64)) t in
  if conditional then frame_push rest t
  else if rest is Some _ then Some (true, [::]) else None.

Definition branch_info C i :=
  match i with
  | BI_br n => Some (false, false, List.nth_error (tc_label C) n)
  | BI_br_if n => Some (true, true, List.nth_error (tc_label C) n)
  | BI_br_table ns n => Some (true, false, same_lab (ns ++ [:: n]) (tc_label C))
  | BI_return => Some (false, false, tc_return C)
  | _ => None
  end.

Theorem branch_frame C i st sel conditional target :
  branch_info C i = Some (sel, conditional, target) ->
  (forall rs, target = Some rs -> size rs <= 1) ->
  frame_view (check_single C st i) =
  match target with
  | Some rs => frame_branch (frame_view st) sel conditional (result_tag rs)
  | None => None
  end.
Proof.
  move=> info.
  have rule :
    check_single C st i =
    match target with
    | Some rs =>
        type_update st (to_ct_list (if sel then rs ++ [:: T_i32] else rs))
          (if conditional then CT_type rs else CT_top_type nil)
    | None => CT_bot
    end.
  { case: i info=> //=.
    - move=> n [<- <- <-]. case E: (List.nth_error _ n)=> [rs|].
      + by rewrite (in_bounds _ _ _ _ E); case: st.
      + by case: (_ < _); case: st.
    - move=> n [<- <- <-]. case E: (List.nth_error _ n)=> [rs|].
      + by rewrite (in_bounds _ _ _ _ E); case: st.
      + by case: (_ < _); case: st.
    - move=> ns n [<- <- <-]. by case: (same_lab _ _); case: st.
    - move=> [<- <- <-]. by case: (tc_return C); case: st. }
  rewrite rule. clear info rule. case: target=> [rs|] // arity.
  have small := arity rs erefl. clear arity.
  rewrite /frame_branch. case: conditional.
  - rewrite signature_frame // /frame_signature.
    by case: rs small=> [|t [|u us]] // _; case: sel.
  - rewrite /type_update.
    have finish a : frame_view (produce a (CT_top_type nil)) =
        if frame_view a is Some _ then Some (true, [::]) else None by case: a.
    rewrite finish arguments_frame.
    by case: rs small=> [|t [|u us]] // _; case: sel.
Qed.

Example parsed_branches :
  List.map run_parse_be [:: [:: x00]; [:: x01]; [:: x0c; x00]; [:: x0d; x00];
    [:: x0e; x01; x00; x01]; [:: x0f]; [:: x0e; x00; x00]] =
  List.map (@Some basic_instruction) [:: BI_unreachable; BI_nop; BI_br 0; BI_br_if 0;
    BI_br_table [:: 0] 1; BI_return; BI_br_table nil 0] /\
  (* The pinned parser requires a literal zero for an empty vector. *)
  run_parse_be [:: x0e; x80; x00; x00] = None.
Proof. vm_compute. split; reflexivity. Qed.

Theorem simple_rules C ts us :
  be_typing C [:: BI_unreachable] (Tf ts us) /\
  (be_typing C [:: BI_nop] (Tf ts us) <-> ts = us).
Proof.
  split; first by apply bet_unreachable.
  split; first by apply Nop_typing.
  move=> ->. rewrite -[us]cats0. by apply bet_weakening, bet_nop.
Qed.

Theorem return_rule C ts us :
  be_typing C [:: BI_return] (Tf ts us) <->
  exists results prefix, tc_return C = Some results /\ ts = prefix ++ results.
Proof.
  split.
  - move/Return_typing=> [rs [p [stack hit]]]. by exists rs, p.
  - move=> [rs [p [hit ->]]]. by apply bet_return.
Qed.

Theorem branch_rule C i ts us :
  be_typing C [:: BI_br i] (Tf ts us) <->
  exists args prefix, List.nth_error (tc_label C) i = Some args /\ ts = prefix ++ args.
Proof.
  split.
  - move/Break_typing=> [a [p [_ [/eqP hit stack]]]]. by exists a, p.
  - move=> [a [p [hit ->]]]. apply bet_br; last by apply/eqP.
    by eapply in_bounds; eauto.
Qed.

Theorem conditional_rule C i ts us :
  be_typing C [:: BI_br_if i] (Tf ts us) <->
  exists prefix args, List.nth_error (tc_label C) i = Some args /\
    us = prefix ++ args /\ ts = us ++ [:: T_i32].
Proof.
  split.
  - move/Br_if_typing=> [p [a [outp [inp [_ /eqP hit]]]]]. by exists p, a.
  - move=> [p [a [hit [outp ->]]]]. rewrite outp -catA.
    apply bet_weakening, bet_br_if; last by apply/eqP.
    by eapply in_bounds; eauto.
Qed.

Theorem table_rule C ids default ts us :
  be_typing C [:: BI_br_table ids default] (Tf ts us) <->
  exists prefix args, ts = prefix ++ args ++ [:: T_i32] /\
    forall i, i \in (ids ++ [:: default]) -> List.nth_error (tc_label C) i = Some args.
Proof.
  split.
  - move/Br_table_typing=> [p [a [stack /allP targets]]].
    exists p, a. split=> // i inside.
    by move/andP: (targets i inside) => [_ /eqP].
  - move=> [p [a [-> targets]]]. apply bet_br_table.
    apply/allP=> i inside. have hit := targets i inside.
    apply/andP. split; last by apply/eqP.
    by eapply in_bounds; eauto.
Qed.

(* In Core 1.0 a structured body has no input parameters. A loop
   branches to its entry, so its label is empty regardless of its result. *)
Example parsed_structures :
  List.map run_parse_be [:: [:: x02; x40; x0b]; [:: x03; x40; x0b];
    [:: x04; x40; x01; x05; x0b]] =
  List.map (@Some basic_instruction) [:: BI_block (Tf nil nil) nil;
    BI_loop (Tf nil nil) nil; BI_if (Tf nil nil) [:: BI_nop] nil].
Proof. vm_compute. reflexivity. Qed.

Definition arm C label results body :=
  be_typing (upd_label C (label :: tc_label C)) body (Tf nil results).

Theorem block_rule C rs body ts us :
  be_typing C [:: BI_block (Tf nil rs) body] (Tf ts us) <->
  us = ts ++ rs /\ arm C rs rs body.
Proof.
  split.
  - move/Block_typing=> [p [-> [-> typed]]]. by rewrite cats0.
  - move=> [-> typed]. rewrite -{1}(cats0 ts).
    by apply bet_weakening, bet_block.
Qed.

Theorem loop_rule C rs body ts us :
  be_typing C [:: BI_loop (Tf nil rs) body] (Tf ts us) <->
  us = ts ++ rs /\ arm C nil rs body.
Proof.
  split.
  - move/Loop_typing=> [p [-> [-> typed]]]. by rewrite cats0.
  - move=> [-> typed]. rewrite -{1}(cats0 ts).
    by apply bet_weakening, bet_loop.
Qed.

Theorem if_rule C rs yes no ts us :
  be_typing C [:: BI_if (Tf nil rs) yes no] (Tf ts us) <->
  exists prefix, ts = prefix ++ [:: T_i32] /\ us = prefix ++ rs /\
    arm C rs rs yes /\ arm C rs rs no.
Proof.
  split.
  - move/If_typing=> [p [-> rest]]. by exists p.
  - move=> [p [-> [-> [left right]]]].
    apply bet_weakening. by apply (@bet_if_wasm C nil rs).
Qed.
Print Assumptions if_rule.
