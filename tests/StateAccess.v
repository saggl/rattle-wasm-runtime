(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith ZArith Lia.
From Wasm Require Import bytes datatypes operations opsem interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream StoreViews MemoryWrites
  MemoryLoads MemoryGrowth MemoryExecution HostExecution StoreEffects MeteredCalls.
From Proof Require ControlTargets LinkedStores GlobalWrites NumericSteps.
Import ListNotations interpreter_func.EmptyHost.
Local Open Scope bool_scope.
Local Notation bits_of := GlobalValues.word.
Local Notation words := ControlTargets.words.
Local Notation bytes_per_page := 65536.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Project the machine's pages onto the byte-addressed images used by
   the WasmCert memory lemmas. Keep the table histories independent of
   the representation of a linear memory. *)
Definition image (m : linear) := (count m * bytes_per_page,snd m).
Definition view s tables :=
  LinkedStores.State (globals s) (map image (memories s)) tables.
Definition agrees s w := exists bases tables, LinkedStores.agrees bases (view s tables) w.

Lemma project_set {A B} (f : A -> B) xs i x :
  map f (StoreViews.set xs i x) = StoreViews.set (map f xs) i (f x).
Proof. revert i. induction xs; intros [|i]; try reflexivity. cbn. now rewrite IHxs. Qed.

Lemma replaced_image s tables i m left :
  view (StoreEffects.replace s i m left) tables =
    LinkedStores.State (globals s) (StoreViews.set (map image (memories s)) i (image m)) tables.
Proof. unfold view. cbn [StoreEffects.replace StoreEffects.update globals memories]. now rewrite project_set. Qed.

Lemma projected s tables i m : nth_error (memories s) i = Some m ->
  nth_error (LinkedStores.memories (view s tables)) i = Some (image m).
Proof. intros hit. cbn [view LinkedStores.memories]. now rewrite nth_error_map,hit. Qed.

Lemma slice_at m n start j : j < n ->
  nth j (slice m start n) 0 = read_byte (snd m) (start+j).
Proof.
  revert start j. induction n as [|n ih]; intros start [|j] inside; try lia.
  - cbn [slice nth]. now rewrite Nat.add_0_r.
  - cbn [slice nth]. rewrite ih by lia. f_equal. lia.
Qed.

Lemma flat_agrees m xs :
  LinkedStores.memory_agrees (image m) xs -> StoreEffects.flat m = xs.
Proof.
  intros [size [_ [same tail]]]. change (count m * bytes_per_page = length xs) in size.
  apply nth_ext with (d:=0) (d':=0); [now rewrite flat_length|].
  intros j inside. rewrite flat_length in inside.
  unfold StoreEffects.flat. rewrite slice_at by exact inside. apply same. lia.
Qed.

Lemma offset_value bs align off k :
  argument bs align off ->
  bits_of (VAL_int32 k) + IndexDecoding.index (skip (bytes bs)) = effective k (N.of_nat off).
Proof.
  intros (mid & a & b). rewrite (proj2 (ControlTargets.decoded _ _ _ a)),
    (proj1 (ControlTargets.decoded _ _ _ b)).
  unfold effective. rewrite N2Nat.inj_add,Nat2N.id.
  change (Z.to_nat (Wasm_int.Int32.unsigned k) + off =
    N.to_nat (Z.to_N (Wasm_int.Int32.unsigned k)) + off).
  now rewrite Z_N_nat.
Qed.

Lemma store_shape op t packed :
  access_at op (BI_store t packed) ->
  54 <= op <= 62 /\ MemoryLoads.width op = access_width t packed.
Proof.
  unfold access_at,row,StackTyping.accesses.
  cbn [List.seq List.combine List.In]. intros hit.
  repeat (destruct hit as [pair|hit]; [
    apply (f_equal (fun p : nat * StackTyping.access => (fst p,snd p 0%N 0%N))) in pair;
    first [discriminate|injection pair as <- <- <-; split; [lia|reflexivity]]|]).
  contradiction.
Qed.

Lemma load_number op t packed : access_at op (BI_load t packed) -> 40 <= op <= 53.
Proof.
  unfold access_at,row,StackTyping.accesses.
  cbn [List.seq List.combine List.In]. intros hit.
  repeat (destruct hit as [pair|hit]; [
    apply (f_equal (fun p : nat * StackTyping.access => (fst p,snd p 0%N 0%N))) in pair;
    first [discriminate|injection pair as <- <- <-; lia]|]).
  contradiction.
Qed.

Local Notation octet := SegmentPlacement.octet.

Lemma payload_bytes n bs :
  little_endian n (little (map octet bs)) =
  map octet (bytes_takefill Integers.Byte.zero n bs).
Proof.
  revert bs. induction n as [|n ih]; intros [|b bs]; try reflexivity.
  - cbn [map little little_endian bytes_takefill]. rewrite Nat.mod_0_l, Nat.div_0_l by lia.
    exact (f_equal (cons 0) (ih [])).
  - assert (small : octet b < 256).
    { unfold SegmentPlacement.octet. apply Nat2Z.inj_lt. rewrite Z2Nat.id.
      - exact (proj2 (Integers.Byte.unsigned_range b)).
      - apply Integers.Byte.unsigned_range. }
    cbn [map little little_endian bytes_takefill].
    rewrite (Nat.mul_comm 256), Nat.mod_add, Nat.div_add by lia.
    rewrite Nat.mod_small, Nat.div_small by assumption. cbn [Nat.add]. now rewrite ih.
Qed.

Lemma store_bytes n v :
  little_endian n (bits_of v) = map octet (payload n v).
Proof.
  pose proof (NumericSteps.serialized_word v) as bits.
  rewrite decoded_bytes in bits. apply Nat2Z.inj in bits. rewrite <- bits. apply payload_bytes.
Qed.

(* For each instruction the memory must be supplied by a real binding.
   There is no case for the machine's default slot zero. *)
Definition bound m ref i :=
  (exists limit, memory (refs m) = Some (i,limit)) /\
  nth_error (inst_memory (f_inst ref)) 0 = Some i.

Lemma memory_step all m f callers s op bs :
  fetched all m f (op,bs) -> 40 <= op <= 64 ->
  step_once all f callers s =
  match access (memory (refs m)) s op bs (operands f) with
  | None => Done (Err (Trap,s))
  | Some (t,xs) => More (continued f xs (locals f)) callers t
  end.
Proof.
  intros [at_m (bodies & body & impl & at_body & item_at)] range.
  unfold step_once. rewrite at_m,impl,at_body,item_at.
  unfold MeteredCalls.instruction,ordinary,structure,opens,memory_op,global,cond,eqb,leb.
  rewrite (proj2 (Nat.leb_le 40 op) ltac:(lia)), (proj2 (Nat.leb_le op 64) ltac:(lia)),
    (proj2 (Nat.leb_gt op 15) ltac:(lia)), Bool.andb_false_r,
    (proj2 (Nat.leb_gt op 4) ltac:(lia)), Bool.andb_false_r.
  repeat match goal with
    | |- context [Nat.eqb op ?k] => rewrite (proj2 (Nat.eqb_neq op k) ltac:(lia))
    end. reflexivity.
Qed.

Definition memory_update s w t after :=
  agrees t after /\ layout after = layout w /\
  globals t = globals s /\ entries t = entries s /\ output t = output s.

Lemma same_layout w ms :
  limits ms = limits (s_mems w) -> layout (upd_s_mem w ms) = layout w.
Proof.
  intros same. unfold layout,GlobalValues.tables.
  cbn [upd_s_mem s_funcs s_globals s_tables s_mems]. now rewrite same.
Qed.

Lemma buffer s w i m :
  agrees s w -> nth_error (memories s) i = Some m ->
  StoreEffects.flat m = nth i (GlobalValues.buffers w) [].
Proof.
  intros (bases & tables & same) slot. pose proof (projected s tables i m slot) as hit.
  unfold image in hit.
  destruct (MemoryWrites.selected _ _ _ _ _ _ same hit) as (mem & found).
  assert (nth i (GlobalValues.buffers w) [] = MemoryWrites.flat (mem_data mem)) as at_i.
  { apply nth_error_nth. unfold GlobalValues.buffers. rewrite nth_error_map,found. reflexivity. }
  rewrite at_i. apply flat_agrees.
  exact (memory_at _ _ _ _ _ _ (proj1 (proj2 same)) hit found).
Qed.

Local Notation reduction w ref code after out :=
  (reduce (host_instance:=host_instance) tt w ref (to_e_list code) tt after ref out).
Local Notation constant v := (AI_basic (BI_const v)).
Local Notation addr k := (BI_const (VAL_int32 k)).

(* The pinned reference leaves sign extension unimplemented. Expose both
   the raw value it returns and the signed Core value the machine uses. *)
Theorem read all m f s w ref i mem op bs align off t packed k tail :
  agrees s w -> bound m ref i -> nth_error (memories s) i = Some mem ->
  fetched all m f (op,bytes bs) -> argument bs align off ->
  access_at op (BI_load t packed) ->
  operands f = bits_of (VAL_int32 k) :: tail ->
  let code := [addr k; BI_load t packed (N.of_nat align) (N.of_nat off)] in
  let start := effective k (N.of_nat off) in
  let n := MemoryLoads.width op in
  let raw := raw_word (snd mem) start n in
  if Nat.leb (start+n) (count mem * bytes_per_page) then
    exists x,
      (forall prev, step_once all f prev s = More (continued f (x::tail) (locals f)) prev s) /\
      reduction w ref code w [constant (of_word t raw)] /\
      Z.of_nat x = core_load n (result_bits op) (signed_load op) raw /\
      bits_of (of_word t raw) = raw /\ bits_of (of_word t x) = x /\
      (signed_load op = false -> x = raw)
  else
    (forall prev, step_once all f prev s = Done (Err (Trap,s))) /\
    reduction w ref code w [AI_trap].
Proof.
  intros same [(limit & slot) index] hit fetched arg row stack code start n raw.
  pose proof (buffer _ _ _ _ same hit) as flat.
  destruct same as (bases & tables & same).
  pose proof (execute_load _ _ _ ref _ _ _ k _ _ _ (N.of_nat align) (N.of_nat off)
    same row index (projected _ _ _ _ hit)) as load.
  cbn zeta in load. fold start n raw in load.
  pose proof (load_number _ _ _ row) as range.
  assert (machine : forall prev, step_once all f prev s =
    if Nat.leb (start+n) (count mem * bytes_per_page)
    then More (continued f (extend n (result_bits op) (signed_load op)
      (MemoryLoads.word n (StoreEffects.flat mem) start)::tail) (locals f)) prev s
    else Done (Err (Trap,s))).
  { intros prev. rewrite (memory_step _ _ _ _ _ _ _ fetched ltac:(lia)), stack.
    unfold access,StoreEffects.load,get_or,cond,eqb,leb. rewrite slot. cbn [fst].
    rewrite (nth_error_nth _ _ _ hit), (offset_value _ _ _ _ arg), flat_length,
      (proj2 (Nat.eqb_neq op 63) ltac:(lia)), (proj2 (Nat.eqb_neq op 64) ltac:(lia)),
      (proj2 (Nat.leb_le op 53) ltac:(lia)). fold start n. now destruct (Nat.leb _ _). }
  destruct (Nat.leb _ _) eqn:ok; [|now split].
  destruct load as [step [value [bits [core unsigned]]]].
  rewrite flat, <- value in machine.
  eexists. split; [exact machine|]. split; [exact step|]. split; [exact core|].
  split; [exact bits|]. split.
  - rewrite word_bits, <- (proj1 (proj2 (load_shape _ _ _ row))). apply Nat.mod_small.
    apply Nat2Z.inj_lt. rewrite core,Nat2Z.inj_pow. unfold core_load.
    apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
  - intros no. now rewrite <- (unsigned no),bits.
Qed.

Theorem write_memory all m f s w ref i mem op bs align off t packed k v tail :
  agrees s w -> bound m ref i -> nth_error (memories s) i = Some mem ->
  fetched all m f (op,bytes bs) -> argument bs align off ->
  access_at op (BI_store t packed) -> types_agree t v = true ->
  operands f = bits_of v :: bits_of (VAL_int32 k) :: tail ->
  let code := [addr k; BI_const v; BI_store t packed (N.of_nat align) (N.of_nat off)] in
  let start := effective k (N.of_nat off) in
  let n := access_width t packed in
  if Nat.leb (start+n) (count mem * bytes_per_page) then
    exists state after, memory_update s w state after /\
      (forall prev, step_once all f prev s = More (continued f tail (locals f)) prev state) /\
      reduction w ref code after []
  else
    (forall prev, step_once all f prev s = Done (Err (Trap,s))) /\
    reduction w ref code w [AI_trap].
Proof.
  intros (bases & tables & same) [(limit & slot) index] hit fetched arg row typed stack code start n.
  pose proof (execute_store _ _ _ ref _ _ _ k v t packed (N.of_nat align) (N.of_nat off)
    same typed index (projected _ _ _ _ hit)) as save.
  cbn zeta in save. fold start n in save.
  destruct (store_shape _ _ _ row) as [range width].
  set (next := (count mem,maximum mem,write_bytes (snd mem) start (map octet (payload n v)))).
  assert (machine : forall prev, step_once all f prev s =
    if Nat.leb (start+n) (count mem * bytes_per_page)
    then More (continued f tail (locals f)) prev (StoreEffects.replace s i next (pages_left s))
    else Done (Err (Trap,s))).
  { intros prev. rewrite (memory_step _ _ _ _ _ _ _ fetched ltac:(lia)), stack.
    unfold access,StoreEffects.save,get_or,cond,eqb,leb. rewrite slot. cbn [fst].
    rewrite (nth_error_nth _ _ _ hit), (offset_value _ _ _ _ arg), flat_length,
      (proj2 (Nat.eqb_neq op 63) ltac:(lia)), (proj2 (Nat.eqb_neq op 64) ltac:(lia)),
      (proj2 (Nat.leb_gt op 53) ltac:(lia)), width, store_bytes. fold start n.
    now destruct (Nat.leb _ _). }
  destruct (Nat.leb _ _) eqn:ok; [|now split].
  destruct save as (ms & kept & step & updated).
  eexists. exists (upd_s_mem w ms). split; [|exact (conj machine step)].
  split; [|split; [now apply same_layout|auto]].
  exists bases,tables. rewrite replaced_image. exact updated.
Qed.

Lemma page_bytes : N.of_nat bytes_per_page = page_size.
Proof. change bytes_per_page with (2 ^ 16). rewrite Nat2N.inj_pow. reflexivity. Qed.

Lemma pages n : count_pages (n * bytes_per_page) = N.of_nat n.
Proof.
  unfold count_pages. rewrite Nat2N.inj_mul.
  rewrite page_bytes. apply N.div_mul. discriminate.
Qed.

Lemma size_bits n : n <= bytes_per_page ->
  bits_of (size_value (N.of_nat n)) = n.
Proof.
  intros small. unfold size_value. rewrite properties.nat_bin,Nat2N.id.
  change (bits_of (of_word T_i32 n) = n). rewrite word_bits. apply Nat.mod_small.
  change (n < 2 ^ 32). eapply Nat.le_lt_trans; [exact small|].
  change (2 ^ 16 < 2 ^ 32). apply Nat.pow_lt_mono_r; lia.
Qed.

Theorem size all m f s w ref i mem bs :
  agrees s w -> bound m ref i -> nth_error (memories s) i = Some mem ->
  valid mem -> fetched all m f (63,bs) ->
  let v := size_value (N.of_nat (count mem)) in
  (forall prev, step_once all f prev s =
    More (continued f (bits_of v :: operands f) (locals f)) prev s) /\
  reduction w ref [BI_current_memory] w [constant v].
Proof.
  intros (bases & tables & same) [(limit & slot) index] hit good fetched v. split.
  - intros prev. rewrite (memory_step _ _ _ _ _ _ _ fetched ltac:(lia)).
    unfold access, get_or, v. rewrite slot. cbn [fst].
    rewrite (nth_error_nth _ _ _ hit),flat_length,Nat.div_mul by discriminate.
    now rewrite size_bits by exact (proj1 good).
  - pose proof (projected _ tables _ _ hit) as image_at. unfold image in image_at.
    destruct (MemoryWrites.selected _ _ _ _ _ _ same image_at) as [m' found].
    pose proof (memory_at _ _ _ _ _ _ (proj1 (proj2 same)) image_at found) as old.
    unfold v. rewrite <- pages. eapply r_current_memory; [|exact found|exact (page_count _ _ _ old)].
    unfold smem_ind. destruct (inst_memory (f_inst ref)); exact index.
Qed.

Definition cap (limit : option N) :=
  match limit with Some n => N.to_nat n | None => bytes_per_page end.

Lemma compare_bound x y : (N.of_nat x <=? y)%N = Nat.leb x (N.to_nat y).
Proof. apply Bool.eq_true_iff_eq. rewrite Nat.leb_le, N.leb_le. lia. Qed.

Lemma permission limit n :
  permitted limit (N.of_nat n) = (Nat.leb n bytes_per_page && Nat.leb n (cap limit)).
Proof.
  unfold permitted,cap. change page_limit with page_size.
  rewrite compare_bound, <- page_bytes,Nat2N.id.
  destruct limit; [now rewrite compare_bound|now rewrite Bool.andb_true_r,Bool.andb_diag].
Qed.

Lemma failure_bits : bits_of (VAL_int32 int32_minus_one) = 2^32 - 1.
Proof.
  change (Z.to_nat (Wasm_int.Int32.unsigned Wasm_int.Int32.mone) = 2^32 - 1).
  rewrite Wasm_int.Int32.unsigned_mone. apply Nat2Z.inj.
  rewrite Nat2Z.inj_sub, Nat2Z.inj_pow,Z2Nat.id; [reflexivity| |].
  - change (0 <= 4294967295)%Z. lia.
  - assert (2 ^ 32 <> 0) by (apply Nat.pow_nonzero; lia). lia.
Qed.

Lemma delta_value c : Wasm_int.N_of_uint i32m c = N.of_nat (bits_of (VAL_int32 c)).
Proof. apply SegmentPlacement.offset_N. Qed.

Definition room s mem n :=
  Nat.leb (count mem + n) bytes_per_page &&
  Nat.leb (count mem + n) (maximum mem) && Nat.leb n (pages_left s).

(* A failed allocation returns -1 without trapping or spending any
   pages. The allowance is shared across all physical memories. *)
Theorem growth all m f s w ref i mem limit bs c tail :
  agrees s w -> bound m ref i -> nth_error (memories s) i = Some mem ->
  valid mem -> maximum mem = cap limit ->
  nth_error (limits (s_mems w)) i = Some (Integers.Byte.zero,limit) ->
  fetched all m f (64,bs) -> operands f = bits_of (VAL_int32 c) :: tail ->
  let delta := bits_of (VAL_int32 c) in
  let ok := room s mem delta in
  let value := if ok then size_value (N.of_nat (count mem)) else VAL_int32 int32_minus_one in
  exists state after, memory_update s w state after /\
    (forall prev, step_once all f prev s =
      More (continued f (bits_of value :: tail) (locals f)) prev state) /\
    pages_left state = (if ok then pages_left s - delta else pages_left s) /\
    (ok = false -> state = s) /\
    reduction w ref [addr c; BI_grow_memory] after [constant value].
Proof.
  intros (bases & tables & same) [(max & slot) index] hit good ceiling info fetched stack delta.
  assert (aligned : N.of_nat (count mem * bytes_per_page) =
    (count_pages (count mem * bytes_per_page) * page_size)%N).
  { now rewrite pages,Nat2N.inj_mul,page_bytes. }
  pose proof (execute_growth _ _ _ ref _ _ _ _ c (N.of_nat (pages_left s))
    same index (projected _ _ _ _ hit) info aligned) as grow.
  unfold grow_result in grow.
  rewrite pages,delta_value, <- Nat2N.inj_add, permission, <- ceiling,
    compare_bound, Nat2N.id in grow. fold delta in grow.
  assert (machine : forall prev, step_once all f prev s =
    let '(state,xs) := StoreEffects.grow s i mem delta tail in
    More (continued f xs (locals f)) prev state).
  { intros prev. rewrite (memory_step _ _ _ _ _ _ _ fetched ltac:(lia)), stack.
    unfold access,get_or. rewrite slot. cbn [fst]. rewrite (nth_error_nth _ _ _ hit).
    fold delta. now destruct (StoreEffects.grow s i mem delta tail). }
  unfold StoreEffects.grow,cond,leb in machine.
  rewrite flat_length,Nat.div_mul in machine by discriminate.
  change (snd (fst mem)) with (maximum mem) in machine.
  fold (room s mem delta) in machine,grow.
  destruct (room s mem delta) eqn:ok; cbn zeta.
  - rewrite N2Nat.inj_mul,Nat2N.id, <- page_bytes, Nat2N.id in grow.
    destruct grow as (ms & kept & updated & step). rewrite size_bits by exact (proj1 good).
    eexists. exists (upd_s_mem w ms). split; [|split; [exact machine|]].
    + split; [|split; [now apply same_layout|auto]].
      exists bases,tables. rewrite replaced_image. exact updated.
    + split; [reflexivity|]. split; [discriminate|exact step].
  - destruct grow as (ms & kept & updated & step).
    exists s,(upd_s_mem w ms). split.
    + split; [now exists bases,tables|split; [now apply same_layout|auto]].
    + rewrite failure_bits. auto.
Qed.

Definition global_at m w ref j k g :=
  (exists tag mut, nth_error (global_refs (refs m)) j = Some (k,tag,mut)) /\
  nth_error (inst_globs (f_inst ref)) j = Some k /\
  nth_error (declarations (layout w)) k = Some g.

Theorem get all m f s w ref j k g bs :
  agrees s w -> global_at m w ref j k g ->
  fetched all m f (35,bytes bs) -> field_at bs j [] ->
  exists v, typeof v = tg_t g /\
    (forall prev, step_once all f prev s =
      More (continued f (bits_of v :: operands f) (locals f)) prev s) /\
    reduction w ref [BI_get_global j] w [constant v].
Proof.
  intros (bases & tables & same) [(tag & mut & slot) [index decl]]
    [at_m (bodies & body & impl & at_body & item_at)] field.
  change (nth_error (map declaration (s_globals w)) k = Some g) in decl.
  rewrite nth_error_map in decl.
  destruct (nth_error (s_globals w) k) as [old|] eqn:current; [|discriminate].
  injection decl as <-. exists (g_val old). split; [reflexivity|]. split.
  - assert (raw : nth_error (globals s) k = Some (bits_of (g_val old))).
    { change (nth_error (LinkedStores.globals (view s tables)) k = Some (bits_of (g_val old))).
      rewrite (proj1 same). unfold GlobalValues.words. now rewrite nth_error_map,current. }
    intros prev. unfold step_once. rewrite at_m,impl,at_body,item_at.
    unfold MeteredCalls.instruction,ordinary,MeteredCalls.global_step,StoreEffects.global_step,get_or.
    rewrite (proj1 (ControlTargets.decoded _ _ _ field)), (nth_error_nth _ _ _ slot).
    cbn [fst]. now rewrite (nth_error_nth _ _ _ raw).
  - apply r_get_global. unfold sglob_val,sglob,sglob_ind. rewrite index.
    cbn [option_bind]. now rewrite current.
Qed.

Theorem put all m f s w ref j k v bs tail :
  agrees s w -> global_at m w ref j k (Build_global_type MUT_mut (typeof v)) ->
  fetched all m f (36,bytes bs) -> field_at bs j [] ->
  operands f = bits_of v :: tail ->
  let state := with_values s (StoreViews.set (globals s) k (bits_of v)) in
  let after := GlobalWrites.assign w k v in
  agrees state after /\ layout after = layout w /\
    (forall prev, step_once all f prev s = More (continued f tail (locals f)) prev state) /\
    reduction w ref [BI_const v; BI_set_global j] after [].
Proof.
  intros (bases & tables & same) [(tag & mut & slot) [index decl]]
    [at_m (bodies & body & impl & at_body & item_at)] field stack state after.
  split; [exists bases,tables; exact (GlobalWrites.assign_agrees _ _ _ k v same)|].
  split; [now apply assign_layout|]. split.
  - intros prev. unfold step_once. rewrite at_m,impl,at_body,item_at.
    unfold MeteredCalls.instruction,ordinary,MeteredCalls.global_step,StoreEffects.global_step,get_or.
    rewrite (proj1 (ControlTargets.decoded _ _ _ field)), (nth_error_nth _ _ _ slot).
    unfold operands in stack. now rewrite stack.
  - change (nth_error (map declaration (s_globals w)) k = Some (Build_global_type MUT_mut (typeof v))) in decl.
    rewrite nth_error_map in decl.
    destruct (nth_error (s_globals w) k) as [[m' old]|] eqn:current; [|discriminate].
    cbn [option_map declaration g_mut] in decl. injection decl as -> _.
    apply r_set_global. eapply GlobalWrites.assign_update; eassumption.
Qed.

Print Assumptions read.
Print Assumptions write_memory.
Print Assumptions size.
Print Assumptions growth.
Print Assumptions get.
Print Assumptions put.
