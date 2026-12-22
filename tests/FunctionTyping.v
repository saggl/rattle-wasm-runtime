(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte.
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Wasm Require Import datatypes datatypes_properties operations typing
  type_checker type_checker_reflects_typing instantiation_spec instantiation_func binary_format_parser.
From Proof Require StackTyping.

(* A control stack for the flat instruction stream. Normalize every if to
   have an explicit else, including when its second arm is empty. *)
Inductive kind := Block | Loop | Then.
Inductive token :=
| Plain (op : basic_instruction)
| Enter (k : kind) (tf : function_type)
| Else
| End.

Fixpoint flatten (op : basic_instruction) : seq token :=
  match op with
  | BI_block tf body => Enter Block tf :: List.flat_map flatten body ++ [:: End]
  | BI_loop tf body => Enter Loop tf :: List.flat_map flatten body ++ [:: End]
  | BI_if tf yes no => Enter Then tf :: List.flat_map flatten yes ++
                        Else :: List.flat_map flatten no ++ [:: End]
  | _ => [:: Plain op]
  end.

(* Save the continuation stack after applying the signature. A bad arm
   poisons that continuation with CT_bot, even if its sibling succeeds. *)
Record frame := Frame {
  parent : t_context;
  resume : checker_type;
  results : result_type;
  alternative : option result_type
}.

Record state := State {
  context : t_context;
  operands : checker_type;
  control : seq frame
}.

Definition guarded (ok : bool) (st : checker_type) := if ok then st else CT_bot.

Definition flat_step (s : state) (item : token) :=
  let '(State C st frames) := s in
  match item with
  | Plain op => State C (check_single C st op) frames
  | Enter k (Tf args rs) =>
      let label := match k with Loop => args | _ => rs end in
      let inputs := match k with Then => args ++ [:: T_i32] | _ => args end in
      let other := match k with Then => Some args | _ => None end in
      let next := type_update st (to_ct_list inputs) (CT_type rs) in
      State (upd_label C (label :: tc_label C)) (CT_type args)
            (Frame C next rs other :: frames)
  | Else | End =>
      match frames with
      | [::] => State C CT_bot [::]
      | Frame outer next rs other :: rest =>
          let after := guarded (c_types_agree st rs) next in
          match item, other with
          | Else, Some args => State C (CT_type args) (Frame outer after rs None :: rest)
          | End, None => State outer after rest
          | _, _ => State outer CT_bot rest
          end
      end
  end.

Definition run code s := List.fold_left flat_step code s.
Definition correct op :=
  forall C st frames,
    run (flatten op) (State C st frames) = State C (check_single C st op) frames.

Lemma run_app xs ys s : run (xs ++ ys) s = run ys (run xs s).
Proof. by apply fold_left_app. Qed.

Lemma run_sequence body (ih : common.TProp.Forall correct body) C st frames :
  run (List.flat_map flatten body) (State C st frames) =
  State C (check C body st) frames.
Proof.
  move: st. induction ih as [|op rest step _ tail]=> st //.
  rewrite /= run_app step. by apply tail.
Qed.

Lemma run_cons x xs s : run (x :: xs) s = run xs (flat_step s x).
Proof. reflexivity. Qed.

Lemma flatten_correct op : correct op.
Proof.
  induction op using basic_instruction_ind'; try by move=> C st frames.
  - destruct f as [args rs]. move=> C st frames.
    rewrite /flatten -/flatten run_cons run_app /flat_step (run_sequence _ X).
    destruct st; try reflexivity. by rewrite /run /= /guarded; case: c_types_agree.
  - destruct f as [args rs]. move=> C st frames.
    rewrite /flatten -/flatten run_cons run_app /flat_step (run_sequence _ X).
    destruct st; try reflexivity. by rewrite /run /= /guarded; case: c_types_agree.
  - destruct f as [args rs]. move=> C st frames.
    rewrite /flatten -/flatten run_cons run_app /flat_step (run_sequence _ X).
    rewrite run_cons run_app /flat_step (run_sequence _ X0).
    destruct st; simpl; unfold check, guarded;
      repeat match goal with
      | |- context [c_types_agree ?x ?y] => destruct (c_types_agree x y)
      end; reflexivity.
Qed.

Theorem body_correct C body st frames :
  run (List.flat_map flatten body) (State C st frames) =
  State C (check C body st) frames.
Proof.
  apply run_sequence. apply common.TProp.List_Forall_Forall.
  apply List.Forall_forall=> op _. by apply flatten_correct.
Qed.

Definition accepts (C : t_context) (code : seq token) (rs : result_type) :=
  let final := run code (State C (CT_type nil) nil) in
  match control final with
  | nil => c_types_agree (operands final) rs
  | _ => false
  end.

Theorem body_typing C body rs :
  accepts C (List.flat_map flatten body) rs <->
  be_typing C body (Tf nil rs).
Proof.
  rewrite /accepts body_correct /=.
  by split; [apply: (elimT (b_e_type_checker_reflects_typing C body (Tf nil rs))) |
             apply: (introT (b_e_type_checker_reflects_typing C body (Tf nil rs)))].
Qed.

(* Read the result of the flat traversal using the same top-first frame
   convention as the AnTT body theorem. Core 1.0 admits at most one result. *)
Theorem body_frame C body rs :
  size rs <= 1 ->
  let final := run (List.flat_map flatten body) (State C (CT_type nil) nil) in
  StackTyping.frame_close (StackTyping.frame_view (operands final)) (StackTyping.result_tag rs) <->
  be_typing C body (Tf nil rs).
Proof.
  move=> arity final. rewrite /final -body_typing /accepts body_correct /=.
  case: rs arity=> [|t [|u us]] // _.
  - by rewrite (StackTyping.ends_frame _ None).
  - by rewrite (StackTyping.ends_frame _ (Some t)).
Qed.

Definition function_context C args locals rs :=
  Build_t_context (tc_types_t C) (tc_func_t C) (tc_global C)
    (tc_table C) (tc_memory C) (args ++ locals) [:: rs] (Some rs).

Definition validate_function C (m : module_func) tf :=
  let '(Mk_typeidx i) := modfunc_type m in
  let '(Tf args rs) := tf in
  match List.nth_error (tc_types_t C) i with
  | None => false
  | Some declared =>
      (declared == tf) &&
      accepts (function_context C args (modfunc_locals m) rs)
              (List.flat_map flatten (modfunc_body m)) rs
  end.

Theorem function_typing C m tf :
  validate_function C m tf <-> module_func_typing C m tf.
Proof.
  destruct m as [[i] locals body], tf as [args rs].
  rewrite /validate_function /module_func_typing /=.
  case E: (List.nth_error _ i)=> [declared|].
  - have bound : i < length (tc_types_t C).
    { apply/ltP. by rewrite -List.nth_error_Some E. }
    rewrite (List.nth_error_nth _ _ (Tf nil nil) E).
    by rewrite bound; split=> [/andP [hit /body_typing typed]|[_ [hit typed]]];
      [split=> // | apply/andP; split=> //; apply/body_typing].
  - move/List.nth_error_None: E=> /leP bound.
    split=> // [[lt _]]. by rewrite ltnNge bound in lt.
Qed.

(* WasmCert's executable checker retains the enclosing locals and labels.
   Both lists are empty in the context built by module_type_checker. *)
Definition declared_type C m :=
  let '(Mk_typeidx i) := modfunc_type m in
  List.nth i (tc_types_t C) (Tf nil nil).

Theorem checker_agrees C m :
  tc_local C = nil -> tc_label C = nil ->
  module_func_type_checker C m = validate_function C m (declared_type C m).
Proof.
  destruct m as [[i] locals body]. move=> locals0 labels0.
  rewrite /module_func_type_checker /validate_function /declared_type /=.
  case E: (List.nth_error _ i)=> [[args rs]|].
  - have bound : i < length (tc_types_t C).
    { apply/ltP. by rewrite -List.nth_error_Some E. }
    rewrite (List.nth_error_nth _ _ (Tf nil nil) E) bound locals0 labels0 eqxx.
    by rewrite /accepts body_correct.
  - by destruct (List.nth _ _ _); rewrite andbF.
Qed.

(* This is the function check performed by module_type_checker. *)
Theorem functions_agree C fs :
  tc_local C = nil -> tc_label C = nil ->
  seq.all (module_func_type_checker C) fs =
  seq.all (fun m => validate_function C m (declared_type C m)) fs.
Proof.
  move=> locals0 labels0. induction fs as [|m fs ih]=> //=.
  by rewrite (checker_agrees C m locals0 labels0) ih.
Qed.

Print Assumptions function_typing.
Print Assumptions functions_agree.

(* The examples have type [] -> [i32], no locals and a single function
   at index zero. None distinguishes a parse failure from a type error. *)
Definition example_type := Tf nil [:: T_i32].
Definition example_context :=
  Build_t_context [:: example_type] [:: example_type] nil nil nil nil nil None.

Definition example (bs : list Byte.byte) :=
  match run_parse_expr bs with
  | Some body =>
      let m := Build_module_func (Mk_typeidx 0) nil body in
      Some (module_func_type_checker example_context m)
  | None => None
  end.
