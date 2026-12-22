(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte NArith PeanoNat.
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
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

(* The split is forced on every accepted stack, including the empty prefix. *)
Definition exact (parsed : option basic_instruction) (row : nat * nat * nat) :=
  exists i top next out,
    parsed = Some i /\ row = signature top next out /\
    forall C ts us, be_typing C [:: i] (Tf ts us) <->
      exists prefix, ts = prefix ++ operands top next /\ us = prefix ++ [:: out].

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
  (forall C ts, check_single C (CT_type ts) i =
    type_update (CT_type ts) (to_ct_list (operands top next)) (CT_type [:: out])) ->
  exact (Some i) (signature top next out).
Proof.
  move=> H. exists i, top, next, out. split=> //; split=> //.
  move=> C. by apply update_typing.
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
  repeat (apply Forall2_cons; [apply numeric; reflexivity | ]).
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

(* Parametric and variable instructions. The parser check uses index zero.
   Each typing theorem quantifies over all contexts, indices and stacks. *)
Example parsed_stack_ops :
  List.map run_parse_be [:: [:: x1a]; [:: x1b]; [:: x20; x00]; [:: x21; x00];
    [:: x22; x00]; [:: x23; x00]; [:: x24; x00]] =
  List.map (@Some basic_instruction) [:: BI_drop; BI_select; BI_get_local 0;
    BI_set_local 0; BI_tee_local 0; BI_get_global 0; BI_set_global 0].
Proof. vm_compute. reflexivity. Qed.

Theorem drop_rule C ts us :
  be_typing C [:: BI_drop] (Tf ts us) <-> exists t, ts = us ++ [:: t].
Proof.
  split; first by apply Drop_typing.
  move=> [t ->]. rewrite -[us in Tf _ us]cats0.
  by apply bet_weakening, bet_drop.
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
  run_parse_be [:: x11; x00; x01] = None.
Proof. vm_compute. auto. Qed.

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

Example parsed_branches :
  List.map run_parse_be [:: [:: x00]; [:: x01]; [:: x0c; x00]; [:: x0d; x00];
    [:: x0e; x01; x00; x01]; [:: x0f]] =
  List.map (@Some basic_instruction) [:: BI_unreachable; BI_nop; BI_br 0; BI_br_if 0;
    BI_br_table [:: 0] 1; BI_return].
Proof. vm_compute. reflexivity. Qed.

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
