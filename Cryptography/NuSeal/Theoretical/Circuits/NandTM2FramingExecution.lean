import Theoretical.Circuits.NandTM2Framing

set_option backward.isDefEq.respectTransparency false

/-! # Exact cell-by-cell framing and composition with the binary NAND interpreter -/
namespace NuSeal.NandTM2Framing
open Turing NandTM2 NandMachine NandArithmetic Compiler

/-- Park each raw bit explicitly. The terminating empty-stack test is counted. -/
theorem park_run (header suffix bits z : List Bool) :
    run header suffix (bits.length + 1) (cfg (some .park) bits [] [] z [] []) =
      some (cfg (some (.suffix (Fin.last suffix.length))) [] [] []
        (bits.reverse ++ z) [] []) := by
  induction bits generalizing z with
  | nil =>
    apply run_prepend ?_ (run_zero _ _ _)
    simp [step, cfg, program, jump]
  | cons b bits ih =>
    have h := run_prepend (s := cfg (some .park) (b :: bits) [] [] z [] [])
      (by simp [step, cfg, program, jump]) (ih (b :: z))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

/-- Write one fixed suffix bit per transition, indexing backwards through the literal. -/
theorem suffix_run (header suffix : List Bool) (i : Nat) (hi : i ≤ suffix.length)
    (bits z : List Bool) :
    run header suffix (i + 1)
      (cfg (some (.suffix ⟨i, by omega⟩)) bits [] [] z [] []) =
      some (cfg (some .restore) (suffix.take i ++ bits) [] [] z [] []) := by
  induction i generalizing bits with
  | zero =>
    apply run_prepend ?_ (run_zero _ _ _)
    simp [step, cfg, program, jump]
  | succ i ih =>
    have hlt : i < suffix.length := by omega
    have h := run_prepend (s := cfg (some (.suffix ⟨i + 1, by omega⟩)) bits [] [] z [] [])
      (t := cfg (some (.suffix ⟨i, by omega⟩)) (suffix[i] :: bits) [] [] z [] [])
      (by simp [step, cfg, program, jump, Fin.cases_succ'])
      (ih (by omega) (suffix[i] :: bits))
    rw [List.take_succ_eq_append_getElem hlt]
    simpa only [List.append_assoc, List.singleton_append] using h

/-- Rewind raw bits explicitly; the suffix remains below them. -/
theorem restore_run (header suffix bits z : List Bool) :
    run header suffix (z.length + 1) (cfg (some .restore) bits [] [] z [] []) =
      some (cfg (some (.header (Fin.last header.length)))
        (z.reverse ++ bits) [] [] [] [] []) := by
  induction z generalizing bits with
  | nil =>
    apply run_prepend ?_ (run_zero _ _ _)
    simp [step, cfg, program, jump]
  | cons b z ih =>
    have h := run_prepend (s := cfg (some .restore) bits [] [] (b :: z) [] [])
      (by simp [step, cfg, program, jump]) (ih (b :: bits))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

/-- Write one fixed header bit per transition, then enter the actual interpreter. -/
theorem header_run (header suffix : List Bool) (i : Nat) (hi : i ≤ header.length)
    (bits : List Bool) :
    run header suffix (i + 1)
      (cfg (some (.header ⟨i, by omega⟩)) bits [] [] [] [] []) =
      some (cfg (some (.interp .loadCount)) (header.take i ++ bits) [] [] [] [] []) := by
  induction i generalizing bits with
  | zero =>
    apply run_prepend ?_ (run_zero _ _ _)
    simp [step, cfg, program, jump]
  | succ i ih =>
    have hlt : i < header.length := by omega
    have h := run_prepend (s := cfg (some (.header ⟨i + 1, by omega⟩)) bits [] [] [] [] [])
      (t := cfg (some (.header ⟨i, by omega⟩)) (header[i] :: bits) [] [] [] [] [])
      (by simp [step, cfg, program, jump, Fin.cases_succ'])
      (ih (by omega) (header[i] :: bits))
    rw [List.take_succ_eq_append_getElem hlt]
    simpa only [List.append_assoc, List.singleton_append] using h

/-- Exact framing overhead: each literal written once, each raw bit moved twice,
plus four terminating control transitions. All auxiliary stacks are empty. -/
theorem framing_run (header suffix bits : List Bool) :
    run header suffix (2 * bits.length + header.length + suffix.length + 4)
      (initList (machine header suffix) bits) =
      some (liftCfg (initList NandTM2.machine (header ++ bits ++ suffix))) := by
  have h := run_trans (park_run header suffix bits [])
    (run_trans (suffix_run header suffix suffix.length le_rfl [] (bits.reverse ++ []))
      (run_trans (restore_run header suffix (suffix.take suffix.length ++ []) (bits.reverse ++ []))
        (header_run header suffix header.length le_rfl
          ((bits.reverse ++ []).reverse ++ (suffix.take suffix.length ++ [])))))
  rw [init_eq, NandTM2.init_eq]
  convert h using 2 <;> simp [liftCfg, cfg, NandTM2.cfg, Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Fixed program bytes, excluding the separately inserted unary arity header. -/
def suffix {n k : Nat} (c : Circuit n k) : List Bool :=
  codeBits (encodeProgram c.program) ++ outputBits (encodeOutputs c)

def header (n : Nat) : List Bool := unaryBits (unary n)

def circuitMachine {n k : Nat} (c : Circuit n k) : FinTM2 := machine (header n) (suffix c)

/-- Measured advice/compiled-literal size, with exactly the established serialization. -/
def literalSize {n k : Nat} (c : Circuit n k) : Nat := (circuitBits c).length

@[simp] theorem literalSize_eq {n k : Nat} (c : Circuit n k) :
    literalSize c = (header n).length + (suffix c).length := by
  simp [literalSize, header, suffix, circuitBits]

def framingClock {n k : Nat} (c : Circuit n k) : Nat := 2 * n + literalSize c + 4

def totalClock {n k : Nat} (c : Circuit n k) : Nat := framingClock c + NandTM2.totalClock c

/-- Raw vector inputs are framed by execution before interpreter execution begins. -/
theorem circuit_run {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    run (header n) (suffix c) (totalClock c) (initList (circuitMachine c) (List.ofFn x)) =
      some (haltList (circuitMachine c) (List.ofFn (c.eval x))) := by
  have hf := framing_run (header n) (suffix c) (List.ofFn x)
  have he := lift_run (header n) (suffix c) (NandTM2.totalClock c)
    (initList NandTM2.machine (NandTM2.encodeInput c x))
  rw [NandTM2.circuit_run] at he
  have hh : header n ++ List.ofFn x ++ suffix c = NandTM2.encodeInput c x := by
    simp [header, suffix, NandTM2.encodeInput, List.append_assoc]
  rw [hh] at hf
  have ht := run_trans hf he
  simpa [totalClock, framingClock, literalSize_eq, circuitMachine,
    NandTM2.halt_eq, NandTM2.cfg, halt_eq, liftCfg, cfg, Nat.add_assoc] using ht

/-- Genuine timed canonical output, including every framing and cleanup transition. -/
def outputsInExactTime {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    TM2OutputsInTime (circuitMachine c) (List.ofFn x) (some (List.ofFn (c.eval x)))
      (totalClock c) where
  steps := totalClock c
  evals_in_steps := circuit_run c x
  steps_le_m := le_rfl

end NuSeal.NandTM2Framing
