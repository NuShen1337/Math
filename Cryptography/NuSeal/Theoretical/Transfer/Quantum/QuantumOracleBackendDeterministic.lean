import Theoretical.Transfer.Quantum.QuantumOracleBackendSequential
import Theoretical.Transfer.Quantum.QuantumOracleBackendResources
import Theoretical.Circuits.NandArithmetic

/-!
# Actual NAND circuits as finite quantum-controller programs

Each NAND gate becomes one actual classical instruction; quantum workspace is
one untouched zero qubit. The probability law is proved to be the deterministic
NAND output law. No implementation predicate or arbitrary classical function
is admitted as a free quantum gate.
-/
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG FiniteRealLaw Compiler WrapperResources
open scoped BigOperators

namespace Deterministic

def olderEmbedding {w C : Nat} (wire : Fin (w + 1) ↪ Fin C) : Fin w ↪ Fin C where
  toFun i := wire i.castSucc
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin (w + 1) => k.val) (wire.injective h)

def nandState {C q : Nat} (left right destination : Fin C)
    (s : Configuration C q) : Configuration C q :=
  ⟨Function.update s.classical destination (!(s.classical left && s.classical right)), s.quantum⟩

def oneNand {C q : Nat} (left right destination : Fin C) : Code C q :=
  .cons ⟨.always, .nand left right destination⟩ .nil

theorem oneNand_expectOutput {C q : Nat} (left right destination : Fin C)
    (s : Configuration C q) (test : Configuration C q → ℝ) :
    (oneNand left right destination).expectOutput s test =
      mass s.quantum * test (nandState left right destination s) := by
  rw [oneNand, Code.expectOutput_cons]
  simp [Code.expectOutput_nil, Instruction.branch, Guard.eval,
    Operation.branch, deterministicBranch, Configuration.zeroBranch, nandState]

def nandCode {n w C q : Nat} (p : NandProgram n w) (wire : Fin w ↪ Fin C) : Code C q :=
  match p with
  | .inputs _ => .nil
  | .step prev left right =>
      (nandCode prev (olderEmbedding wire)).append
        (oneNand (wire left.castSucc) (wire right.castSucc) (wire (Fin.last _)))

def runNand {n w C q : Nat} (p : NandProgram n w) (wire : Fin w ↪ Fin C)
    (s : Configuration C q) : Configuration C q :=
  match p with
  | .inputs _ => s
  | .step prev left right =>
      nandState (wire left.castSucc) (wire right.castSucc) (wire (Fin.last _))
        (runNand prev (olderEmbedding wire) s)

@[simp] theorem nandCode_length {n w C q : Nat} (p : NandProgram n w)
    (wire : Fin w ↪ Fin C) : (nandCode (q := q) p wire).length = p.gates := by
  induction p with
  | inputs => rfl
  | step prev left right ih => simp [nandCode, ih, oneNand, Code.length, NandProgram.gates]

@[simp] theorem runNand_quantum {n w C q : Nat} (p : NandProgram n w)
    (wire : Fin w ↪ Fin C) (s : Configuration C q) : (runNand p wire s).quantum = s.quantum := by
  induction p with
  | inputs => rfl
  | step prev left right ih => exact ih _

theorem nandCode_expectOutput {n w C q : Nat} (p : NandProgram n w)
    (wire : Fin w ↪ Fin C) (s : Configuration C q) (test : Configuration C q → ℝ) :
    (nandCode p wire).expectOutput s test = mass s.quantum * test (runNand p wire s) := by
  induction p generalizing s test with
  | inputs => exact Code.expectOutput_nil s test
  | step prev left right ih =>
      rw [nandCode, Code.expectOutput_append_of_continuation
        (continuation := fun t => test (nandState
          (wire left.castSucc) (wire right.castSucc) (wire (Fin.last _)) t))]
      · exact ih _ _ _
      · intro t
        exact oneNand_expectOutput _ _ _ t test

theorem inputWire_val {n w : Nat} (p : NandProgram n w) (i : Fin n) :
    (p.inputWire i).val = i.val := by
  induction p with
  | inputs => rfl
  | step prev left right ih => exact ih

theorem runNand_reads {n w C q : Nat} (p : NandProgram n w)
    (wire : Fin w ↪ Fin C) (s : Configuration C q) (i : Fin w) :
    (runNand p wire s).classical (wire i) =
      p.eval (fun j => s.classical (wire (p.inputWire j))) i := by
  induction p with
  | inputs => rfl
  | @step w prev left right ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [runNand, nandState, Function.update_self, NandProgram.eval,
          Fin.lastCases_last, NandProgram.inputWire]
        have hl := ih (olderEmbedding wire) left
        have hr := ih (olderEmbedding wire) right
        exact congrArg₂ (fun l r => !(l && r)) hl hr
      · have hne : wire j.castSucc ≠ wire (Fin.last w) :=
          fun h => Fin.castSucc_ne_last j (wire.injective h)
        simp only [runNand, nandState, Function.update_of_ne hne, NandProgram.eval,
          Fin.lastCases_castSucc, NandProgram.inputWire]
        exact ih (olderEmbedding wire) j

end Deterministic

/-- An exact deterministic embedding into the fixed quantum/classical alphabet. -/
def fromNand {n m : Nat} (c : NandArithmetic.Circuit n m) : Primitive n m where
  classicalPrivate := c.gates
  quantumExtra := 0
  code := Deterministic.nandCode c.program (finCongr c.program.wire_count).toEmbedding
  output i := finCongr c.program.wire_count (c.output i)

@[simp] theorem fromNand_code_length {n m : Nat} (c : NandArithmetic.Circuit n m) :
    (fromNand c).code.length = c.gates := Deterministic.nandCode_length _ _

theorem fromNand_law {n m : Nat} (c : NandArithmetic.Circuit n m) (x : Bits n) :
    (fromNand c).law x = FiniteRealLaw.pure (c.eval x) := by
  apply eq_of_expect_eq
  intro test
  rw [Primitive.law_expectOutput, expect_pure]
  change (Deterministic.nandCode c.program (finCongr c.program.wire_count).toEmbedding).expectOutput
    ((fromNand c).initial x) _ = _
  rw [Deterministic.nandCode_expectOutput]
  have hm : mass ((fromNand c).initial x).quantum = 1 := mass_zeroState _
  rw [hm, one_mul]
  congr 1
  funext i
  change (Deterministic.runNand c.program (finCongr c.program.wire_count).toEmbedding
    ((fromNand c).initial x)).classical
      (finCongr c.program.wire_count (c.output i)) = c.eval x i
  have hin (j : Fin n) :
      ((fromNand c).initial x).classical (finCongr c.program.wire_count (c.program.inputWire j)) = x j := by
    have hidx : finCongr c.program.wire_count (c.program.inputWire j) = j.castAdd c.gates := by
      apply Fin.ext
      exact Deterministic.inputWire_val c.program j
    rw [hidx]
    change Fin.append x (fun _ : Fin c.gates => false) (j.castAdd c.gates) = x j
    exact Fin.append_left _ _ _
  have hread := Deterministic.runNand_reads c.program
    (finCongr c.program.wire_count).toEmbedding ((fromNand c).initial x) (c.output i)
  have hin' : (fun j => ((fromNand c).initial x).classical
      ((finCongr c.program.wire_count).toEmbedding (c.program.inputWire j))) = x :=
    funext hin
  rw [hin'] at hread
  exact hread

theorem fromNand_polynomialFamily {inputs outputs : Nat → Nat}
    (c : ∀ N, NandArithmetic.Circuit (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hg : PolynomiallyBounded (fun N => (c N).gates)) :
    PolynomialFamily (fun N => fromNand (c N)) := by
  apply polynomialFamily_of_dimensions _ hi ho hg (polynomiallyBounded_const 0)
  simpa only [fromNand_code_length] using hg

end NuSeal.QuantumOracleBackend
