(* SPDX-License-Identifier: Apache-2.0 *)
(* The provider adds its argument to its global, stores the low byte and
   either returns it or traps. The caller has a different global zero. *)
From Coq Require Import List Arith Strings.Byte ZArith Lia.
From Wasm Require Import datatypes operations opsem binary_format_parser interpreter_func
  instantiation_spec instantiation_func.
From Proof Require Import FunctionBridge SegmentPlacement GlobalValues StoreViews
  LinkedStores MemoryWrites MemoryLoads MemoryExecution FunctionExecution LinkedExports.
Import ListNotations interpreter_func.EmptyHost.

Definition update_type := Tf [T_i32] [T_i32].
Definition query_type := Tf [] [T_i32].
Definition owner := Build_instance [update_type;query_type] [0;1;2] [] [0] [0].
Definition client := Build_instance [update_type;Tf [] []] [0;3] [] [0] [1].
Definition const n := BI_const (int_value n).
Definition store8 := BI_store T_i32 (Some Tp_i8) 0%N 0%N.
Definition load8 := BI_load T_i32 (Some (Tp_i8,SX_U)) 0%N 0%N.
Definition update (trap : bool) :=
  [BI_get_local 0; BI_get_global 0; BI_binop T_i32 (Binop_i BOI_add);
   BI_set_global 0; const 0; BI_get_global 0; store8] ++
  (if trap then [BI_unreachable] else []) ++ [const 0; load8; BI_return].
Definition start := [const 1; const 41; BI_call 0; store8].
Definition limit := Build_limits 1%N None.
Definition initial trap : store_record :=
  Build_store_record
    [FC_func_native owner update_type [] (update trap);
     FC_func_native owner query_type [] [BI_get_global 0];
     FC_func_native owner query_type [] [const 0; BI_load T_i32 None 2%N 0%N];
     FC_func_native client (Tf [] []) [] start]
    [] [mem_mk limit] [Build_global MUT_mut (int_value 1); Build_global MUT_mut (int_value 7)].

Definition link provider consumer :=
  match option_bind (fun m => interp_instantiate empty_store_record m []) (run_parse_module provider),
        decode_named [] consumer, run_parse_module consumer with
  | Some (s,_,exports,None), Some d, Some m =>
      Instantiation.by_name [ImportResolution.Provider [101;110;118] exports] s (source d) m
  | _,_,_ => None
  end.

Definition before := State [1;7] [new_memory limit] [].
Definition updated pages := State [42;7] [(fst (new_memory limit),pages)] [].
Definition first := StoreViews.write_bytes [] 0 [42].
Definition last (trap : bool) := if trap then first else StoreViews.write_bytes first 1 [42].

Lemma matched trap : agrees [] before (initial trap).
Proof.
  split; [reflexivity|]. split; [|constructor].
  change (Forall2 memory_agrees [new_memory limit] [map octet (contents (mem_mk limit))]).
  unfold limit. rewrite zero_memory. apply (fresh_memories [Build_limits 1%N None]).
  constructor; [change (1 <= 65536); apply le_n_S, Nat.le_0_l|constructor].
Qed.

Lemma observed trap :
  read_byte (last trap) 0 = 42 /\ read_byte (last trap) 1 = if trap then 0 else 42.
Proof.
  assert (bound : 2 <= 2^32) by (apply (Nat.pow_le_mono_r 2 1 32); lia).
  destruct trap; unfold last, first;
    repeat (rewrite write_read by (cbn [length]; eapply Nat.le_trans; [|exact bound]; lia));
    split; reflexivity.
Qed.

Lemma provider_steps trap :
  executes (layout (initial trap)) (callee_frame owner [int_value 41] []) [T_i32]
    before (update trap) (updated first) (if trap then None else Some [int_value 42]).
Proof.
  set (suffix := (if trap then [BI_unreachable] else []) ++ [const 0; load8; BI_return]).
  set (stores := const 0 :: BI_get_global 0 :: store8 :: suffix).
  set (add := BI_binop T_i32 (Binop_i BOI_add)).
  set (save := BI_set_global 0 :: stores).
  eapply continued with (stack:=[]) (code:=[BI_get_local 0]) (rest:=BI_get_global 0 :: add :: save);
    [eapply get_local with (v:=int_value 41); reflexivity|].
  eapply continued with (stack:=[int_value 41]) (code:=[BI_get_global 0]) (rest:=add :: save);
    [eapply get_global with (k:=0) (m:=MUT_mut) (t:=T_i32) (x:=1); reflexivity|].
  eapply continued with (stack:=[]) (code:=[const 41; const 1; add]) (rest:=save);
    [apply (addition _ _ _ T_i32 41 1 eq_refl)|].
  eapply continued with (stack:=[]) (code:=[const 42; BI_set_global 0]) (rest:=stores);
    [eapply set_global with (k:=0); reflexivity|].
  eapply continued with (stack:=[int_value 0]) (code:=[BI_get_global 0]) (rest:=store8 :: suffix);
    [eapply get_global with (k:=0) (m:=MUT_mut) (t:=T_i32) (x:=42); reflexivity|].
  eapply continued with (stack:=[]) (code:=[const 0; const 42; store8]) (rest:=suffix)
    (next:=updated first) (values:=[]).
  - refine (write_memory _ _ _ 0 (fst (new_memory limit)) [] (Wasm_int.Int32.repr 0)
      (int_value 42) T_i32 (Some Tp_i8) 0%N 0%N _ _ _); reflexivity.
  - unfold suffix. destruct trap.
    + eapply failed with (stack:=[]) (code:=[BI_unreachable]) (rest:=[const 0; load8; BI_return]).
      apply unreachable.
    + eapply continued with (stack:=[]) (code:=[const 0; load8]) (rest:=[BI_return]).
      * refine (read_memory _ _ _ 0 (fst (new_memory limit)) first (Wasm_int.Int32.repr 0)
          45 T_i32 (Some (Tp_i8,SX_U)) 0%N 0%N _ _ _ _); try reflexivity.
        unfold access_at, row, StackTyping.accesses. do 5 right. now left.
      * apply (returned _ _ _ [] [int_value 42] []).
Qed.

Lemma client_steps trap :
  executes (layout (initial trap)) (callee_frame client [] []) []
    before start (updated (last trap)) (if trap then None else Some []).
Proof.
  destruct trap.
  - eapply trapped_call with (stack:=[int_value 1]) (args:=[int_value 41]) (j:=0)
      (rest:=[store8]) (a:=0) (owner:=owner) (results:=[T_i32]) (locals:=[]) (body:=update true);
      [reflexivity|reflexivity|exact (provider_steps true)].
  - eapply called with (stack:=[int_value 1]) (args:=[int_value 41]) (j:=0)
      (rest:=[store8]) (a:=0) (owner:=owner) (results:=[T_i32]) (locals:=[]) (body:=update false)
      (next:=updated first) (vs:=[int_value 42]); [reflexivity|reflexivity|exact (provider_steps false)|].
    eapply continued with (stack:=[]) (code:=[const 1;const 42;store8]) (rest:=[])
      (next:=updated (last false)) (values:=[]).
    + refine (write_memory _ _ _ 0 (fst (new_memory limit)) first (Wasm_int.Int32.repr 1)
        (int_value 42) T_i32 (Some Tp_i8) 0%N 0%N _ _ _); reflexivity.
    + exact (ended _ _ _ []).
Qed.

Lemma observable_bytes trap after :
  agrees [] (updated (last trap)) after ->
  exists bytes, nth_error (GlobalValues.buffers after) 0 = Some bytes /\
    nth_error bytes 0 = Some 42 /\ nth_error bytes 1 = Some (if trap then 0 else 42).
Proof.
  intros same.
  assert (nth_error (memories (updated (last trap))) 0 =
    Some (fst (new_memory limit),last trap)) as index by reflexivity.
  destruct (selected _ _ _ _ _ _ same index) as [m hit].
  destruct (memory_at _ _ _ _ _ _ (proj1 (proj2 same)) index hit) as [len [_ reads]].
  set (bytes := flat (mem_data m)) in *.
  change (fst (new_memory limit) = length bytes) in len.
  change (same_bytes (last trap) bytes) in reads.
  assert (1 < length bytes) as room.
  { rewrite <- len. apply le_n_S, le_n_S, Nat.le_0_l. }
  destruct (observed trap) as [lo hi].
  exists bytes. split.
  - unfold GlobalValues.buffers. rewrite nth_error_map, hit. reflexivity.
  - clear len. split; [rewrite <- lo|rewrite <- hi]; rewrite reads by lia;
      apply nth_error_nth'; lia.
Qed.

Definition call_effect (trap : bool) provider consumer :=
  exists s exps addr, link provider consumer = Some (s,client,exps,Some addr) /\
    forall caller, exists after,
      GlobalValues.words after = [42;7] /\
      (exists bytes, nth_error (GlobalValues.buffers after) 0 = Some bytes /\
        nth_error bytes 0 = Some 42 /\ nth_error bytes 1 = Some (if trap then 0 else 42)) /\
      reduce_trans (host_instance:=host_instance)
        (tt,s,caller,[AI_invoke addr]) (tt,after,caller,if trap then [AI_trap] else []).

Theorem run_linked_call trap provider consumer :
  link provider consumer =
    Some (initial trap,client,[Build_module_export [x67] (MED_global (Mk_globalidx 1))],Some 3) ->
  call_effect trap provider consumer.
Proof.
  intros linked. unfold call_effect. do 3 eexists. split; [exact linked|]. intro caller.
  destruct (execute_invocation [] _ before 3 [] client [] [] start _ _ caller
    (matched trap) eq_refl (client_steps trap)) as [after [post [_ steps]]].
  exists after. split; [symmetry; exact (proj1 post)|].
  split; [now apply observable_bytes|]. destruct trap; exact steps.
Qed.

Print Assumptions run_linked_call.
