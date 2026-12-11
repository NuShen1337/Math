import Theoretical.Hierarchy.Advice.RawParityDecisionModel

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.BoundedFanInCompiler
  LocalArithmetization.CoordinateCircuit BinarySumCheckField

def wordParityCoinCountFor : Option CircuitQuery → Nat
  | none => 0
  | some q =>
    let lowered := lowerCircuit (withNoFixedInputs q.2)
    let rounds := gateCheckerRounds lowered
    rounds * width rounds (degreeBound lowered.constraints)

def wordParityCoinCount (word : List Bool) : Nat := wordParityCoinCountFor (readParityCircuit word)

def wordParityCoinCountBound (length : Nat) : Nat :=
  (4 * length) * width (4 * length) (9 * length + 1)

private def packCoefficientTape (rounds h : Nat) :
    (Fin (rounds * h) → Bool) ≃ (Fin rounds → Coefficients h) where
  toFun bits r := (vectorCode h).symm (fun i => bits (finProdFinEquiv (r, i)))
  invFun tape j :=
    let pair := finProdFinEquiv.symm j
    vectorCode h (tape pair.1) pair.2
  left_inv bits := by
    funext j
    simp
    exact congrArg bits (finProdFinEquiv.apply_symm_apply j)
  right_inv tape := by
    funext r
    apply (vectorCode h).injective
    simp

def wordCheckerTapeEquiv : (parsed : Option CircuitQuery) →
    (Fin (wordParityCoinCountFor parsed) → Bool) ≃ WordCheckerTapeFor parsed
  | none =>
    ⟨fun _ => (), fun _ => Fin.elim0, fun bits => funext fun i => i.elim0,
      fun u => by cases u; rfl⟩
  | some q => packCoefficientTape _ _

/-- Use an ordinary tape of independent bits for all random choices.
Each block is the full coefficient vector for one interpolation round. -/
def checkPackedWordParityDecision (word : List Bool) (bits : Fin (wordParityCoinCount word) → Bool) :
    OracleDecision (List Bool) Bool :=
  checkWordParityDecision word (wordCheckerTapeEquiv (readParityCircuit word) bits)

end NPOracle.BinaryResidue
