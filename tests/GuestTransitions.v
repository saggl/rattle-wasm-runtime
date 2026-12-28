(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia ZArith FunctionalExtensionality.
From Wasm Require Import datatypes.
From Proof Require Import IndexDecoding HostExecution MeteredCalls EntryExecution.
From Proof Require IntegerBridge IntegerSteps NumericSteps FrameSteps StoreViews StoreEffects
  BodyStream ControlTargets Requests.
Import ListNotations.
Local Open Scope bool_scope.
Local Opaque Nat.pow Nat.div Nat.modulo.
Module I := IntegerSteps.
Module N := NumericSteps.
Module B := IntegerBridge.
Local Notation word := GlobalValues.word.

(* The integer implementation checked in Lean applies to bounded words.
   Other operations and malformed stacks retain the flat frame rules. *)
Definition applies b a n op x y :=
  ((Nat.leb b op && Nat.ltb op (b+10)) || (Nat.leb a op && Nat.ltb op (a+15))) &&
  Nat.ltb x (2^n) && Nat.ltb y (2^n).

Definition binary op x y :=
  if applies 70 106 32 op x y || applies 81 124 64 op x y
  then B.binary_integer op x y
  else N.binary_value op x y.

Lemma typed b n op x y :
  N.integer_pair b n x y ->
  (b <= op < b + 10 \/ I.base n <= op < I.base n + 15) ->
  B.binary_integer op (word x) (word y) = N.binary_value op (word x) (word y).
Proof.
  intros pair [comparison|arithmetic].
  - replace op with (b + (op-b)) by lia.
    apply (B.compare_dispatch _ _ _ _ _ pair). lia.
  - assert (I.pair n x y) as words by (destruct pair; constructor).
    set (k := op - I.base n). assert (k < 15) as small by (unfold k; lia).
    replace op with (I.base n+k) by (unfold k; lia).
    rewrite (B.dispatch _ _ _ _ words small).
    destruct (nth_error I.arithmetic_ops k) as [r|] eqn:row.
    + symmetry. exact (I.arithmetic_dispatch _ _ _ _ _ words row).
    + apply nth_error_None in row. change (15 <= k) in row. lia.
Qed.

Lemma range b a n op x y :
  applies b a n op x y = true ->
  (b <= op < b + 10 \/ a <= op < a + 15) /\ x < 2 ^ n /\ y < 2 ^ n.
Proof.
  unfold applies. rewrite !Bool.andb_true_iff,Bool.orb_true_iff,
    !Bool.andb_true_iff,!Nat.leb_le,!Nat.ltb_lt. tauto.
Qed.

Lemma binary_exact : binary = N.binary_value.
Proof.
  apply FunctionalExtensionality.functional_extensionality. intro op.
  apply FunctionalExtensionality.functional_extensionality. intro x.
  apply FunctionalExtensionality.functional_extensionality. intro y.
  unfold binary. destruct (_ || _) eqn:active; [|reflexivity].
  apply Bool.orb_true_iff in active as [yes|yes];
    apply range in yes as [rows [X Y]].
  - rewrite (I.A32.no_wrap _ X),(I.A32.no_wrap _ Y).
    exact (typed _ _ _ _ _ (N.integers32 _ _) rows).
  - rewrite (I.A64.no_wrap _ X),(I.A64.no_wrap _ Y).
    exact (typed _ _ _ _ _ (N.integers64 _ _) rows).
Qed.

Definition unary op x :=
  if (existsb (Nat.eqb op) (B.unary_codes 32) && Nat.ltb x (2^32)) ||
     (existsb (Nat.eqb op) (B.unary_codes 64) && Nat.ltb x (2^64))
  then B.unary_integer op x
  else N.unary op x.

Lemma unary_exact : unary = N.unary.
Proof.
  apply functional_extensionality. intro op.
  apply functional_extensionality. intro x. unfold unary.
  destruct (_ || _) eqn:active; [|reflexivity].
  apply B.unary_dispatch.
  rewrite Bool.orb_true_iff,!Bool.andb_true_iff,!Nat.ltb_lt,!existsb_exists in active.
  destruct active as [[(v & hit & eq) X]|[(v & hit & eq) X]];
    apply Nat.eqb_eq in eq; subst; auto.
Qed.

(* Rattle computes a 64-bit bit pattern even for an i32 immediate. *)
Definition numeric (ins : item) stack env :=
  let '(op,raw) := ins in
  if Nat.eqb op 65 then Some (B.constant_bits raw mod 2 ^ 32 :: stack,env)
  else if Nat.eqb op 66 then Some (B.constant_bits raw :: stack,env)
  else FrameSteps.move unary binary ins stack env.

Lemma numeric_exact ins stack env : numeric ins stack env = N.step ins stack env.
Proof.
  destruct ins as [op raw]. unfold numeric.
  destruct (Nat.eqb op 65) eqn:narrow.
  - apply Nat.eqb_eq in narrow. subst. rewrite B.literal32. reflexivity.
  - destruct (Nat.eqb op 66) eqn:wide.
    + apply Nat.eqb_eq in wide. subst. rewrite B.literal64. reflexivity.
    + now rewrite unary_exact,binary_exact.
Qed.

(* In an indirect call, read the final table after applying segments
   in source order. The target must have the requested signature before
   the depth limit can affect the outcome. *)
Definition target all m es j k addr :=
  exists id size cap sig, table (refs m) = Some (id,size,cap) /\
    StoreViews.table_lookup es id k None = Some addr /\
    nth_error (types m) j = Some sig /\ signature all addr = Some sig.

Definition transfer all addr f prev s :=
  match signature all addr with
  | None => Done (Err (Unsupported,s))
  | Some (ps,rs) =>
    if Nat.leb 1023 (length prev) then Done (Err (Exhausted,s))
    else let args := rev (firstn (length ps) (operands f)) in
         let caller := update f (skipn (length ps) (operands f)) in
         More (start addr args rs) (caller :: prev) s
  end.

Lemma transfer_exact all addr f prev s :
  transfer all addr f prev s = enter all addr f prev s.
Proof.
  unfold transfer,signature,enter,cond,ltb.
  destruct (nth_error all _) as [m|]; [|reflexivity].
  destruct (nth_error (funcs m) _) as [[id [ps rs]]|]; [|reflexivity].
  rewrite Nat.leb_antisym. now destruct (Nat.ltb _ _).
Qed.

Lemma direct id functions i :
  Requests.func_addr id functions i = StoreViews.F.address id functions i.
Proof.
  unfold Requests.func_addr,StoreViews.F.address,StoreViews.get_or. rewrite lookup.
  destruct (nth_error functions i) as [addr|] eqn:hit.
  - symmetry. now apply nth_error_nth.
  - apply nth_error_None in hit. symmetry. now apply nth_overflow.
Qed.

Definition indirect all m f prev s j move :=
  let k := StoreViews.get_or (operands f) 0 0 mod 2 ^ 32 in
  (exists addr, target all m (entries s) j k addr /\
    transfer all addr (update (next f) (tl (operands f))) prev s = move) \/
  ((forall addr, ~ target all m (entries s) j k addr) /\ Done (Err (Trap,s)) = move).

Lemma indirect_exact all m f prev s j move :
  indirect all m f prev s j move <-> call all m (next f) prev s 17 j = move.
Proof.
  unfold indirect. set (k := StoreViews.get_or (operands f) 0 0 mod 2 ^ 32).
  assert (tl (operands f) = drop 1 (operands f)) as tail by now destruct (operands f).
  rewrite tail. unfold call. change (BodyStream.eqb 17 16) with false. cbn [cond].
  change (operands (next f)) with (operands f). fold k.
  split.
  - intros [(addr & found & <-)|[miss <-]].
    + rewrite (proj2 (resolved _ _ _ _ _ _) found). now rewrite transfer_exact.
    + destruct (resolve _ _ _ _ _) as [addr|] eqn:hit; [|reflexivity].
      exfalso. apply (miss addr). now apply resolved.
  - destruct (resolve _ _ _ _ _) as [addr|] eqn:hit; intros result.
    + left. exists addr. split; [now apply resolved|now rewrite transfer_exact].
    + right. split; [|assumption]. intros addr found.
      apply (proj2 (resolved _ _ _ _ _ _)) in found. congruence.
Qed.

(* The flat model supplies the control, state and operand primitives.
   Integer operations use the implementation equations above. *)
Definition action all m items f prev s (ins : item) move :=
  let '(op,bs) := ins in
  if Nat.eqb op 16 then
    let addr := Requests.func_addr (fst (address f)) (functions (refs m)) (IndexDecoding.index bs) in
    transfer all addr (next f) prev s = move
  else if Nat.eqb op 17 then indirect all m f prev s (IndexDecoding.index bs) move
  else if structure op then
    let pos := ControlTargets.advance items (pc f) (labels f) (operands f) ins (returns f) in
    More (address f,arguments f,returns f,pos,locals f) prev s = move
  else if Nat.eqb op 0 then Done (Err (Trap,s)) = move
  else if global op then
    let '(t,xs) := StoreEffects.global_step (global_refs (refs m)) s op bs (operands f) in
    More (continued f xs (locals f)) prev t = move
  else if memory_op op then
    match StoreEffects.access (memory (refs m)) s op bs (operands f) with
    | None => Done (Err (Trap,s)) = move
    | Some (t,xs) => More (continued f xs (locals f)) prev t = move
    end
  else match numeric ins (operands f) (locals f) with
    | None => Done (Err (Trap,s)) = move
    | Some (xs,env) => More (continued f xs env) prev s = move
    end.

Lemma action_exact all m items f prev s ins move :
  action all m items f prev s ins move <-> instruction all m items f prev s ins = move.
Proof.
  destruct ins as [op bs]. unfold action,instruction,cond,BodyStream.eqb.
  destruct (Nat.eqb op 16) eqn:plain.
  - apply Nat.eqb_eq in plain. subst op. now rewrite transfer_exact,direct.
  - destruct (Nat.eqb op 17) eqn:table.
    + apply Nat.eqb_eq in table. subst op. apply indirect_exact.
    + destruct (structure op); [reflexivity|]. destruct (Nat.eqb op 0); [reflexivity|].
      unfold ordinary,cond. destruct (global op).
      * unfold global_step. change (operands (next f)) with (operands f).
        destruct (StoreEffects.global_step _ _ _ _ _) as [t xs]. reflexivity.
      * destruct (memory_op op).
        -- destruct (StoreEffects.access _ _ _ _ _) as [[t xs]|]; reflexivity.
        -- rewrite numeric_exact. destruct (N.step _ _ _) as [[xs env]|]; reflexivity.
Qed.
