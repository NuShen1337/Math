import Theoretical.Circuits.NandTM2

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Kernel-checked timed execution of the flat binary NAND TM2 -/
namespace NuSeal.NandTM2
open NandMachine NandArithmetic Compiler

@[simp] theorem stepAux_bitJump (f : Bool → Label) (r : Register)
    (s : Stack → List Bool) :
    Turing.TM2.stepAux (bitJump f) r s = ⟨some (f (r.getD false)), none, s⟩ := by
  cases r with
  | none => rfl
  | some b => cases b <;> rfl

/-- Consume the actual unary header one input cell per transition. -/
theorem loadCount_run (n : Nat) (p c : List Bool) :
    run (n + 1) (cfg (some .loadCount) (unaryBits (unary n) ++ p) c [] [] [] []) =
      some (cfg (some .loadInput) p (List.replicate n true ++ c) [] [] [] []) := by
  induction n generalizing c with
  | zero =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, jump, unaryBits, unary]
  | succ n ih =>
    have h := run_prepend (s := cfg (some .loadCount)
      (unaryBits (unary (n + 1)) ++ p) c [] [] [] [])
      (t := cfg (some .loadCount) (unaryBits (unary n) ++ p) (true :: c) [] [] [] [])
      (by simp [step, cfg, program, jump, unaryBits, unary, List.replicate_succ]) (ih (true :: c))
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using h

/-- The arity counter controls loading of exactly the raw input bits. -/
theorem loadInput_run (bits p z : List Bool) :
    run (bits.length + 1)
      (cfg (some .loadInput) (bits ++ p) (List.replicate bits.length true) [] z [] []) =
      some (cfg (some .restoreInput) p [] [] (bits.reverse ++ z) [] []) := by
  induction bits generalizing z with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, jump]
  | cons b bits ih =>
    have h := run_prepend (s := cfg (some .loadInput) ((b :: bits) ++ p)
      (List.replicate (b :: bits).length true) [] z [] [])
      (t := cfg (some .loadInput) (bits ++ p) (List.replicate bits.length true) [] (b :: z) [] [])
      (by simp [step, cfg, program, jump, List.replicate_succ]) (ih (b :: z))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem restoreInput_run (p z w : List Bool) :
    run (z.length + 1) (cfg (some .restoreInput) p [] w z [] []) =
      some (cfg (some .gates) p [] (z.reverse ++ w) [] [] []) := by
  induction z generalizing w with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, move, jump]
  | cons b z ih =>
    have h := run_prepend (s := cfg (some .restoreInput) p [] w (b :: z) [] [])
      (by simp [step, cfg, program, move, jump]) (ih (b :: w))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem input_run (bits p : List Bool) :
    run (3 * bits.length + 3)
      (cfg (some .loadCount) (unaryBits (unary bits.length) ++ bits ++ p) [] [] [] [] []) =
      some (cfg (some .gates) p [] bits [] [] []) := by
  have h := run_trans (by simpa using loadCount_run bits.length (bits ++ p) [])
    (run_trans (loadInput_run bits p []) (restoreInput_run p (bits.reverse ++ []) []))
  simpa [List.append_assoc, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    show 3 * bits.length = bits.length + bits.length + bits.length by omega] using h

/-- Consume one unary address directly from the flat input, moving table cells. -/
theorem leftScan_run (i : Unary) (p w z r o : List Bool) :
    run (i.length + 1) (cfg (some .leftScan) (unaryBits i ++ p) [] w z r o) =
      some (cfg (some (.leftRestore (readBit i w))) p []
        (w.drop i.length) ((w.take i.length).reverse ++ z) r o) := by
  induction i generalizing w z with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, unaryBits, readBit]
  | cons u i ih =>
    cases w with
    | nil =>
      have h := run_prepend (s := cfg (some .leftScan) (unaryBits (u :: i) ++ p) [] [] z r o)
        (by simp [step, cfg, program, move, jump, unaryBits]) (ih [] z)
      simpa [readBit, Nat.add_assoc] using h
    | cons b w =>
      have h := run_prepend (s := cfg (some .leftScan) (unaryBits (u :: i) ++ p) [] (b :: w) z r o)
        (by simp [step, cfg, program, move, jump, unaryBits]) (ih w (b :: z))
      simpa [readBit, List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem leftRestore_run (b : Bool) (p z w r o : List Bool) :
    run (z.length + 1) (cfg (some (.leftRestore b)) p [] w z r o) =
      some (cfg (some (.rightScan b)) p [] (z.reverse ++ w) [] r o) := by
  induction z generalizing w with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, move, jump]
  | cons a z ih =>
    have h := run_prepend (s := cfg (some (.leftRestore b)) p [] w (a :: z) r o)
      (by simp [step, cfg, program, move, jump]) (ih (a :: w))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem left_run (i : Unary) (p w r o : List Bool) :
    run (lookupTime w.length i) (cfg (some .leftScan) (unaryBits i ++ p) [] w [] r o) =
      some (cfg (some (.rightScan (readBit i w))) p [] w [] r o) := by
  have h := run_trans (leftScan_run i p w [] r o)
    (leftRestore_run (readBit i w) p ((w.take i.length).reverse ++ []) (w.drop i.length) r o)
  simpa [lookupTime, List.take_append_drop, Nat.min_comm,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem rightScan_run (a : Bool) (i : Unary) (p w z r o : List Bool) :
    run (i.length + 1) (cfg (some (.rightScan a)) (unaryBits i ++ p) [] w z r o) =
      some (cfg (some (.rightRestore a (readBit i w))) p []
        (w.drop i.length) ((w.take i.length).reverse ++ z) r o) := by
  induction i generalizing w z with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, unaryBits, readBit]
  | cons u i ih =>
    cases w with
    | nil =>
      have h := run_prepend (s := cfg (some (.rightScan a)) (unaryBits (u :: i) ++ p) [] [] z r o)
        (by simp [step, cfg, program, move, jump, unaryBits]) (ih [] z)
      simpa [readBit, Nat.add_assoc] using h
    | cons b w =>
      have h := run_prepend (s := cfg (some (.rightScan a)) (unaryBits (u :: i) ++ p) [] (b :: w) z r o)
        (by simp [step, cfg, program, move, jump, unaryBits]) (ih w (b :: z))
      simpa [readBit, List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem rightRestore_run (a b : Bool) (p z w r o : List Bool) :
    run (z.length + 1) (cfg (some (.rightRestore a b)) p [] w z r o) =
      some (cfg (some (.nand a b)) p [] (z.reverse ++ w) [] r o) := by
  induction z generalizing w with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, move, jump]
  | cons v z ih =>
    have h := run_prepend (s := cfg (some (.rightRestore a b)) p [] w (v :: z) r o)
      (by simp [step, cfg, program, move, jump]) (ih (v :: w))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem right_run (a : Bool) (i : Unary) (p w r o : List Bool) :
    run (lookupTime w.length i) (cfg (some (.rightScan a)) (unaryBits i ++ p) [] w [] r o) =
      some (cfg (some (.nand a (readBit i w))) p [] w [] r o) := by
  have h := run_trans (rightScan_run a i p w [] r o)
    (rightRestore_run a (readBit i w) p ((w.take i.length).reverse ++ []) (w.drop i.length) r o)
  simpa [lookupTime, List.take_append_drop, Nat.min_comm,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h


theorem appendRestore_run (p z w r o : List Bool) :
    run (z.length + 1) (cfg (some .appendRestore) p [] w z r o) =
      some (cfg (some .gates) p [] (z.reverse ++ w) [] r o) := by
  induction z generalizing w with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, move, jump]
  | cons b z ih =>
    have h := run_prepend (s := cfg (some .appendRestore) p [] w (b :: z) r o)
      (by simp [step, cfg, program, move, jump]) (ih (b :: w))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem appendScan_run (b : Bool) (p w z r o : List Bool) :
    run (w.length + 1) (cfg (some (.appendScan b)) p [] w z r o) =
      some (cfg (some .appendRestore) p [] [b] (w.reverse ++ z) r o) := by
  induction w generalizing z with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, jump]
  | cons a w ih =>
    have h := run_prepend (s := cfg (some (.appendScan b)) p [] (a :: w) z r o)
      (by simp [step, cfg, program, jump]) (ih (a :: z))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem append_run (b : Bool) (p w r o : List Bool) :
    run (2 * w.length + 2) (cfg (some (.appendScan b)) p [] w [] r o) =
      some (cfg (some .gates) p [] (w ++ [b]) [] r o) := by
  have h := run_trans (appendScan_run b p w [] r o)
    (appendRestore_run p (w.reverse ++ []) [b] r o)
  simpa [Nat.mul_comm, Nat.mul_two, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem gate_run (left right : Unary) (p w r o : List Bool) :
    run (gateTime w.length (left, right))
      (cfg (some .gates) (true :: (unaryBits left ++ unaryBits right ++ p)) [] w [] r o) =
      some (cfg (some .gates) p [] (w ++ [!(readBit left w && readBit right w)]) [] r o) := by
  have h₁ : run 1 (cfg (some .gates)
      (true :: (unaryBits left ++ unaryBits right ++ p)) [] w [] r o) =
      some (cfg (some .leftScan) (unaryBits left ++ unaryBits right ++ p) [] w [] r o) := by
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, jump]
  have h₂ := left_run left (unaryBits right ++ p) w r o
  have h₃ := right_run (readBit left w) right p w r o
  have h₄ : run 1 (cfg (some (.nand (readBit left w) (readBit right w))) p [] w [] r o) =
      some (cfg (some (.appendScan (!(readBit left w && readBit right w)))) p [] w [] r o) := by
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, jump]
  have h₅ := append_run (!(readBit left w && readBit right w)) p w r o
  have h := run_trans (run_trans (run_trans (run_trans h₁ (by simpa [List.append_assoc] using h₂)) h₃) h₄) h₅
  convert h using 2
  simp [gateTime]
  omega

theorem code_run (code : List Gate) (p w r o : List Bool) :
    run (codeTime w.length code) (cfg (some .gates) (codeBits code ++ p) [] w [] r o) =
      some (cfg (some .gates) (false :: p) [] (evalCode code w) [] r o) := by
  induction code generalizing w with
  | nil => rfl
  | cons gate code ih =>
    rcases gate with ⟨left, right⟩
    have h := run_trans (gate_run left right (codeBits code ++ p) w r o)
      (ih (w ++ [!(readBit left w && readBit right w)]))
    simpa [codeBits, List.append_assoc, codeTime, evalCode] using h

theorem outputScan_run (i : Unary) (p w z r o : List Bool) :
    run (i.length + 1) (cfg (some .outputScan) (unaryBits i ++ p) [] w z r o) =
      some (cfg (some (.outputRewind (readBit i w))) p []
        (w.drop i.length) ((w.take i.length).reverse ++ z) r o) := by
  induction i generalizing w z with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, unaryBits, readBit]
  | cons u i ih =>
    cases w with
    | nil =>
      have h := run_prepend (s := cfg (some .outputScan) (unaryBits (u :: i) ++ p) [] [] z r o)
        (by simp [step, cfg, program, move, jump, unaryBits]) (ih [] z)
      simpa [readBit, Nat.add_assoc] using h
    | cons b w =>
      have h := run_prepend (s := cfg (some .outputScan) (unaryBits (u :: i) ++ p) [] (b :: w) z r o)
        (by simp [step, cfg, program, move, jump, unaryBits]) (ih w (b :: z))
      simpa [readBit, List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem outputRewind_run (b : Bool) (p z w r o : List Bool) :
    run (z.length + 1) (cfg (some (.outputRewind b)) p [] w z r o) =
      some (cfg (some .outputs) p [] (z.reverse ++ w) [] (b :: r) o) := by
  induction z generalizing w with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, jump]
  | cons a z ih =>
    have h := run_prepend (s := cfg (some (.outputRewind b)) p [] w (a :: z) r o)
      (by simp [step, cfg, program, jump]) (ih (a :: w))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem output_lookup_run (i : Unary) (p w r o : List Bool) :
    run (lookupTime w.length i) (cfg (some .outputScan) (unaryBits i ++ p) [] w [] r o) =
      some (cfg (some .outputs) p [] w [] (readBit i w :: r) o) := by
  have h := run_trans (outputScan_run i p w [] r o)
    (outputRewind_run (readBit i w) p ((w.take i.length).reverse ++ []) (w.drop i.length) r o)
  simpa [lookupTime, List.take_append_drop, Nat.min_comm,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem outputsScan_run (outs : List Unary) (w r o : List Bool) :
    run ((outs.map (fun i => lookupTime w.length i + 1)).sum + 1)
      (cfg (some .outputs) (outputBits outs) [] w [] r o) =
      some (cfg (some .clearWires) [] [] w []
        ((outs.map (fun i => readBit i w)).reverse ++ r) o) := by
  induction outs generalizing r with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, jump, outputBits]
  | cons i outs ih =>
    have h₁ : run 1 (cfg (some .outputs) (outputBits (i :: outs)) [] w [] r o) =
        some (cfg (some .outputScan) (unaryBits i ++ outputBits outs) [] w [] r o) := by
      apply run_prepend ?_ (run_zero _)
      simp [step, cfg, program, jump, outputBits]
    have h := run_trans (run_trans h₁ (output_lookup_run i (outputBits outs) w r o))
      (ih (readBit i w :: r))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Canonical halt requires consuming the table, not deleting a whole list. -/
theorem clearWires_run (w r o : List Bool) :
    run (w.length + 1) (cfg (some .clearWires) [] [] w [] r o) =
      some (cfg (some .reverseOutput) [] [] [] [] r o) := by
  induction w with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, jump]
  | cons b w ih =>
    simpa [Nat.add_assoc] using run_prepend
      (s := cfg (some .clearWires) [] [] (b :: w) [] r o)
      (by simp [step, cfg, program, jump]) ih

theorem reverseOutput_run (r o : List Bool) :
    run (r.length + 1) (cfg (some .reverseOutput) [] [] [] [] r o) =
      some (cfg none [] [] [] [] [] (r.reverse ++ o)) := by
  induction r generalizing o with
  | nil =>
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, stop]
  | cons b r ih =>
    have h := run_prepend (s := cfg (some .reverseOutput) [] [] [] [] (b :: r) o)
      (by simp [step, cfg, program, jump]) (ih (b :: o))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

theorem outputs_run (outs : List Unary) (w : List Bool) :
    run (outputsTime w.length outs + w.length + 1)
      (cfg (some .outputs) (outputBits outs) [] w [] [] []) =
      some (cfg none [] [] [] [] [] (outs.map (fun i => readBit i w))) := by
  have h := run_trans (outputsScan_run outs w [] [])
    (run_trans (clearWires_run w ((outs.map (fun i => readBit i w)).reverse ++ []) [])
      (reverseOutput_run ((outs.map (fun i => readBit i w)).reverse ++ []) []))
  simpa [outputsTime, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Actual TM2 transition count, including header loading and table cleanup. -/
def totalClock {n k : Nat} (c : Circuit n k) : Nat := totalTime c + n + c.wires + 2

/-- Every input reaches the standard canonical halt with exactly circuit.eval. -/
theorem circuit_run {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    run (totalClock c) (Turing.initList machine (encodeInput c x)) =
      some (Turing.haltList machine (List.ofFn (c.eval x))) := by
  let code := encodeProgram c.program
  let outs := encodeOutputs c
  let bits := List.ofFn x
  let w := evalCode code bits
  have h₁ := input_run bits (codeBits code ++ outputBits outs)
  have h₂ := code_run code (outputBits outs) bits [] []
  have h₃ : run 1 (cfg (some .gates) (false :: outputBits outs) [] w [] [] []) =
      some (cfg (some .outputs) (outputBits outs) [] w [] [] []) := by
    apply run_prepend ?_ (run_zero _)
    simp [step, cfg, program, jump]
  have h₄ := outputs_run outs w
  have h := run_trans (run_trans (run_trans h₁ h₂) h₃) h₄
  dsimp [bits, w, code, outs] at h
  rw [outputs_encode_correct] at h
  rw [init_eq, halt_eq]
  convert h using 2 <;> simp [totalClock, totalTime, encodeInput, List.append_assoc,
    ← c.program.wire_count]
  omega

end NuSeal.NandTM2
