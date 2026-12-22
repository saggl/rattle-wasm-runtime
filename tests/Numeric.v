(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte.
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Wasm Require Import datatypes operations typing type_checker
  binary_format_parser type_checker_reflects_typing.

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

Lemma numeric i top next out :
  (forall C ts, check_single C (CT_type ts) i =
    type_update (CT_type ts) (to_ct_list (operands top next)) (CT_type [:: out])) ->
  exact (Some i) (signature top next out).
Proof.
  move=> H. exists i, top, next, out. split=> //; split=> //.
  move=> C ts us. split.
  - move/b_e_type_checker_reflects_typing=> checked.
    change (is_true (c_types_agree (check_single C (CT_type ts) i) us)) in checked.
    rewrite H in checked. move/type_update_type_agree: checked => [prefix [/eqP -> ->]].
    by exists prefix.
  - move=> [prefix [-> ->]]. apply bet_weakening.
    apply/b_e_type_checker_reflects_typing.
    change (c_types_agree (check_single C (CT_type (operands top next)) i) [:: out]).
    by rewrite H /type_update /consume ct_suffix_self size_ct_list subnn take0 /= eqxx.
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
