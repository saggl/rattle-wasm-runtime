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

(* A Core 1.0 label has either no operand or one operand. Project every
   label, including the implicit function label, in innermost-first order. *)
Module S := StackTyping.

Definition small (rs : result_type) := size rs <= 1.
Definition labels (ls : seq result_type) := List.map S.result_tag ls.
Definition narrow (ls : seq result_type) := List.Forall (fun rs => is_true (small rs)) ls.

Lemma small_at ls n rs :
  narrow ls -> List.nth_error ls n = Some rs -> small rs.
Proof.
  move=> /List.Forall_forall all hit. apply: all. exact: (List.nth_error_In _ _ hit).
Qed.

Lemma same_tag xs ys :
  small xs -> small ys -> (S.result_tag xs == S.result_tag ys) = (xs == ys).
Proof.
  case: xs=> [|[] [|x xs]] //; by case: ys=> [|[] [|y ys]].
Qed.

Fixpoint uniform (ids ls : seq nat) (t : nat) :=
  match ids with
  | nil => true
  | n :: rest =>
      match List.nth_error ls n with
      | Some u => (u == t) && uniform rest ls t
      | None => false
      end
  end.

Definition table_target (ids ls : seq nat) :=
  match ids with
  | nil => None
  | n :: rest =>
      match List.nth_error ls n with
      | Some t => if uniform rest ls t then Some t else None
      | None => None
      end
  end.

Lemma uniform_correct ids ls rs :
  narrow ls -> small rs ->
  same_lab_h ids ls rs = if uniform ids (labels ls) (S.result_tag rs) then Some rs else None.
Proof.
  move=> bounded arity. induction ids as [|n ids ih]=> //=.
  rewrite /labels List.nth_error_map. case hit: (List.nth_error ls n)=> [ts|].
  - have bound := S.in_bounds _ _ _ _ hit.
    rewrite leqNgt bound /= (same_tag _ _ (small_at _ _ _ bounded hit) arity).
    by case: eqP=> [->|] //.
  - by case: (_ <= _).
Qed.

Lemma table_correct ids ls :
  narrow ls ->
  option_map S.result_tag (same_lab ids ls) = table_target ids (labels ls) /\
  (forall rs, same_lab ids ls = Some rs -> small rs).
Proof.
  move=> bounded. case: ids=> [|n ids] /=; first by split.
  rewrite /labels List.nth_error_map. case hit: (List.nth_error ls n)=> [ts|].
  - have bound := S.in_bounds _ _ _ _ hit.
    have arity := small_at _ _ _ bounded hit.
    rewrite leqNgt bound /= (uniform_correct _ _ _ bounded arity) /labels.
    by case: uniform; split=> // _ [<-].
  - by case: (_ <= _); split.
Qed.

Definition active := option (bool * seq nat).

(* Ordinary instructions can reuse WasmCert's checker on just the active
   operands. A table or memory contributes only its presence bit.
   Its declared minimum and maximum cannot affect instruction typing. *)
Definition base C :=
  let empty := Build_limits BinNums.N0 None in
  Build_t_context (tc_types_t C) (tc_func_t C) (tc_global C)
    (if nilp (tc_table C) then nil else [:: Build_table_type empty ELT_funcref])
    (if nilp (tc_memory C) then nil else [:: empty])
    (tc_local C) nil None.

(* Only a frame_view is restored. The inverse needs to handle exactly
   the four value tags and the unknown operand in a polymorphic frame. *)
Definition value_of (t : nat) :=
  match t with 127 => T_i32 | 126 => T_i64 | 125 => T_f32 | _ => T_f64 end.

Definition aux_of t := if t == 0 then CTA_any else CTA_some (value_of t).

Definition restore (st : active) :=
  match st with
  | None => CT_bot
  | Some (false, ts) => CT_type (map value_of (rev ts))
  | Some (true, ts) => CT_top_type (map aux_of (rev ts))
  end.

Lemma restore_view st : restore (S.frame_view st) = st.
Proof.
  case: st=> [ts|ts|] //=; rewrite revK.
  - by congr CT_top_type; elim: ts=> [|[|[]] ts /= ->].
  - by congr CT_type; elim: ts=> [|[] ts /= ->].
Qed.

Definition branch (st : active) (sel conditional : bool) (t : option nat) :=
  if t is Some tag then S.frame_branch st sel conditional tag else None.

Definition leaf C ls ret st op :=
  match op with
  | BI_br n => branch st false false (List.nth_error ls n)
  | BI_br_if n => branch st true true (List.nth_error ls n)
  | BI_br_table ids n => branch st true false (table_target (ids ++ [:: n]) ls)
  | BI_return => branch st false false ret
  | _ => S.frame_view (check_single C (restore st) op)
  end.

Definition ordinary op :=
  match op with BI_block _ _ | BI_loop _ _ | BI_if _ _ _ => false | _ => true end.

Definition returns C := option_map S.result_tag (tc_return C).
Definition single C := forall rs, tc_return C = Some rs -> small rs.

Lemma branch_correct C st op sel cond target :
  S.branch_info C op = Some (sel, cond, target) ->
  (forall rs, target = Some rs -> small rs) ->
  S.frame_view (check_single C st op) =
  branch (S.frame_view st) sel cond (option_map S.result_tag target).
Proof.
  move=> info bound. rewrite (S.branch_frame C op st sel cond target info bound).
  by case: target info bound.
Qed.

Lemma leaf_correct C st op :
  ordinary op -> narrow (tc_label C) -> single C ->
  S.frame_view (check_single C st op) =
  leaf (base C) (labels (tc_label C)) (returns C) (S.frame_view st) op.
Proof.
  move=> plain bounded ret. rewrite /leaf restore_view.
  case: op plain=> //; try by destruct C as [? ? ? [|] [|] ? ? ?].
  - move=> n _. rewrite /labels List.nth_error_map.
    apply: branch_correct=> // rs. exact: (small_at _ _ _ bounded).
  - move=> n _. rewrite /labels List.nth_error_map.
    apply: branch_correct=> // rs. exact: (small_at _ _ _ bounded).
  - move=> ids n _. have [same bound] := table_correct (ids ++ [:: n]) _ bounded.
    rewrite -same. by apply: branch_correct.
  - move=> _. rewrite /returns. by apply: branch_correct.
Qed.

(* The binary format of Core 1.0 gives each structured instruction
   no parameters and at most one result. *)
Fixpoint core (op : basic_instruction) : bool :=
  match op with
  | BI_block (Tf args rs) body | BI_loop (Tf args rs) body =>
      [&& nilp args, small rs & seq.all core body]
  | BI_if (Tf args rs) yes no =>
      [&& nilp args, small rs, seq.all core yes & seq.all core no]
  | _ => true
  end.

Definition action := t_context -> seq nat -> option nat -> active -> active.
Definition steps (code : seq action) C ls ret st :=
  List.fold_left (fun st step => step C ls ret st) code st.

Definition arm (code : seq action) C ls ret label result :=
  S.frame_close (steps code C (label :: ls) ret (Some (false, nil))) result.

Fixpoint scoped (op : basic_instruction) : action :=
  fun C ls ret st =>
  match op with
  | BI_block (Tf _ rs) body =>
      let t := S.result_tag rs in
      if arm (List.map scoped body) C ls ret t t then S.frame_push st t else None
  | BI_loop (Tf _ rs) body =>
      let t := S.result_tag rs in
      if arm (List.map scoped body) C ls ret 64 t then S.frame_push st t else None
  | BI_if (Tf _ rs) yes no =>
      let t := S.result_tag rs in
      if arm (List.map scoped yes) C ls ret t t && arm (List.map scoped no) C ls ret t t
      then S.frame_push (S.frame_pop st 127) t else None
  | _ => leaf C ls ret st op
  end.

Definition agrees op :=
  forall C st, narrow (tc_label C) -> single C -> core op ->
  S.frame_view (check_single C st op) =
  scoped op (base C) (labels (tc_label C)) (returns C) (S.frame_view st).

Lemma scoped_sequence body (ih : common.TProp.Forall agrees body) C st :
  narrow (tc_label C) -> single C -> seq.all core body ->
  S.frame_view (check C body st) =
  steps (List.map scoped body) (base C) (labels (tc_label C)) (returns C) (S.frame_view st).
Proof.
  move=> bounded ret. move: st. induction ih as [|op rest step _ tail]=> st //=.
  move=> /andP [one more]. rewrite /check /= -/check.
  by rewrite (tail _ more) (step _ _ bounded ret one).
Qed.

Lemma scoped_arm body (ih : common.TProp.Forall agrees body) C label rs :
  narrow (tc_label C) -> single C -> small label -> small rs -> seq.all core body ->
  c_types_agree (check (upd_label C (label :: tc_label C)) body (CT_type nil)) rs =
  arm (List.map scoped body) (base C) (labels (tc_label C)) (returns C)
      (S.result_tag label) (S.result_tag rs).
Proof.
  move=> bounded ret lab arity shape.
  have inner : narrow (label :: tc_label C) by constructor.
  have run := scoped_sequence body ih (upd_label C (label :: tc_label C))
                                (CT_type nil) inner ret shape.
  case: rs arity=> [|t [|u us]] // _.
  - by rewrite (S.ends_frame _ None) run.
  - by rewrite (S.ends_frame _ (Some t)) run.
Qed.

Lemma resume_frame st args rs (ok : bool) :
  small rs ->
  S.frame_view (if st == CT_bot then CT_bot else
    if ok then type_update st (to_ct_list args) (CT_type rs) else CT_bot) =
  if ok then S.frame_signature (S.frame_view st) args rs else None.
Proof.
  move=> arity. case: ok; last by case: st.
  rewrite -S.signature_frame //. by case: st.
Qed.

Lemma scoped_correct op : agrees op.
Proof.
  induction op using basic_instruction_ind'; try by
    move=> C st bounded ret _; apply: leaf_correct.
  - destruct f as [[|a args] rs]; last by move=> C st _ _.
    move=> C st bounded ret /and3P [_ arity shape].
    have valid := scoped_arm _ X C rs rs bounded ret arity arity shape.
    rewrite /check in valid. rewrite /check_single -/check_single /scoped -/scoped.
    by rewrite valid resume_frame.
  - destruct f as [[|a args] rs]; last by move=> C st _ _.
    move=> C st bounded ret /and3P [_ arity shape].
    have valid := scoped_arm _ X C nil rs bounded ret isT arity shape.
    rewrite /check in valid. rewrite /check_single -/check_single /scoped -/scoped.
    by rewrite valid resume_frame.
  - destruct f as [[|a args] rs]; last by move=> C st _ _.
    move=> C st bounded ret /and4P [_ arity yes no].
    have left := scoped_arm _ X C rs rs bounded ret arity arity yes.
    have right := scoped_arm _ X0 C rs rs bounded ret arity arity no.
    rewrite /check in left right. rewrite /check_single -/check_single /scoped -/scoped.
    by rewrite left right resume_frame.
Qed.

Definition scoped_body C body rs :=
  S.frame_close
    (steps (List.map scoped body) (base C) (labels (tc_label C)) (returns C) (Some (false, nil)))
    (S.result_tag rs).

Theorem scoped_typing C body rs :
  narrow (tc_label C) -> single C -> seq.all core body -> small rs ->
  scoped_body C body rs <-> be_typing C body (Tf nil rs).
Proof.
  move=> bounded ret shape arity.
  have ih : common.TProp.Forall agrees body.
  { apply common.TProp.List_Forall_Forall.
    apply List.Forall_forall=> op _. by apply scoped_correct. }
  rewrite -(body_frame _ _ _ arity) body_correct.
  by rewrite /= (scoped_sequence _ ih C (CT_type nil) bounded ret shape).
Qed.

(* Check the declared type and start the body with its function label.
   A missing type index still fails before any body is inspected. *)
Definition scoped_function C (m : module_func) tf :=
  let '(Tf args rs) := tf in
  let '(Mk_typeidx i) := modfunc_type m in
  match List.nth_error (tc_types_t C) i with
  | None => false
  | Some declared =>
      (declared == tf) &&
      scoped_body (function_context C args (modfunc_locals m) rs) (modfunc_body m) rs
  end.

Theorem scoped_function_typing C m args rs :
  seq.all core (modfunc_body m) -> small rs ->
  scoped_function C m (Tf args rs) <-> module_func_typing C m (Tf args rs).
Proof.
  move=> shape arity. rewrite -function_typing /scoped_function /validate_function.
  case: (modfunc_type m)=> i. case: (List.nth_error _ i)=> [declared|] //.
  have inner : narrow [:: rs] by constructor.
  have ret : single (function_context C args (modfunc_locals m) rs) by move=> _ [<-].
  case: (declared == Tf args rs)=> //=. rewrite body_typing.
  exact (scoped_typing (function_context C args (modfunc_locals m) rs) _ rs inner ret shape arity).
Qed.

Print Assumptions scoped_function_typing.

(* The same check applies to all definitions, with a fresh label per
   function and no labels or locals carried over from the module. *)
Definition core_function C m :=
  let '(Tf _ rs) := declared_type C m in
  seq.all core (modfunc_body m) && small rs.

Theorem scoped_functions C fs :
  tc_local C = nil -> tc_label C = nil -> seq.all (core_function C) fs ->
  seq.all (module_func_type_checker C) fs =
  seq.all (fun m => scoped_function C m (declared_type C m)) fs.
Proof.
  move=> locals0 labels0. rewrite (functions_agree _ _ locals0 labels0).
  induction fs as [|m fs ih]=> //= /andP [shape rest].
  rewrite (ih rest). congr (_ && _).
  rewrite /core_function in shape.
  case: (declared_type C m) shape=> [args rs] /andP [body arity].
  apply/idP/idP.
  - by move/function_typing/(scoped_function_typing _ _ _ _ body arity).
  - by move/(scoped_function_typing _ _ _ _ body arity)/function_typing.
Qed.

Print Assumptions scoped_functions.

(* The examples have type [] -> [i32], no locals and a single function
   at index zero. Parsing and agreement are required even on rejection. *)
Definition example_type := Tf nil [:: T_i32].
Definition example_context :=
  Build_t_context [:: example_type] [:: example_type] nil nil nil nil nil None.

Definition example (bs : list Byte.byte) :=
  match run_parse_expr bs with
  | Some body =>
      let m := Build_module_func (Mk_typeidx 0) nil body in
      let accepted := module_func_type_checker example_context m in
      if seq.all core body && (scoped_function example_context m example_type == accepted)
      then Some accepted else None
  | None => None
  end.
