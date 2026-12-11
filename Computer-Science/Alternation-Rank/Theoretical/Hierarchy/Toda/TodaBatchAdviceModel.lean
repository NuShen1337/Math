import Theoretical.Hierarchy.Toda.TodaPaddedBatchModel
import Theoretical.Hierarchy.Advice.RawParityConstructedAffineModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue BinaryIrreducible LocalArithmetization BatchAdvice
  RawParityWitnessVerifierTM

variable (A : PolynomialSATBatchDecision)

def Accurate : Prop := ∀ w : List Bool,
  3 * eventCount (Transcript (A.coins.eval w.length)) (fun t =>
    A.output answerBit w t ≠ wordCircuitParity w) ≤ Fintype.card (Transcript (A.coins.eval w.length))

def limit (n : Nat) := parityCoordinateWordBound n (selectedParityFieldWidth n)

noncomputable def positions (n : Nat) :=
  let h := selectedParityFieldWidth n
  (degreeBound (parityConstraints n) + 1) * (h * (parityRepeats n h * slots A (limit n)))

noncomputable section

abbrev Row (n : Nat) :=
  let h := selectedParityFieldWidth n
  let k := adviceTapeCount n (positions A n)
  (Fin k → ((Fin n → Coefficients h) × ParityRepeatTape n h (A.coins.eval (limit n)))) ×
    Fin (k * positions A n + 1)

abbrev Evidence (n : Nat) :=
  let k := adviceTapeCount n (positions A n)
  (Fin k → Transcript (positions A n)) × (Fin k → Fin (positions A n) → Transcript (width A (limit n)))

def checkRow (n : Nat) (modulus : Coefficients (selectedParityFieldWidth n))
    [Fact (Irreducible (monicCandidate (selectedParityFieldWidth n) modulus))]
    (e : Coefficients (selectedParityFieldWidth n) ≃ Residue modulus) (row : Row A n)
    (x : Transcript n) (guess : Bool) (witness : Evidence A n) : Bool := by
  classical
  let sim := amplified A (limit n) n (selectedParityFieldWidth n)
  let nodes := e ∘ selectedParityNodes n
  let query := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATQueries n modulus e sim
  let respond := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATResponse n modulus e sim
  let readBit (v : Residue modulus) : Bool := decide (v = 1)
  exact checkSATCertificates
    (fun j => affineBatchQueries nodes query (fun i => bit (x i)) (e ∘ (row.1 j).1,(row.1 j).2))
    (fun j => affineBatchOut nodes respond readBit (fun i => bit (x i)) (e ∘ (row.1 j).1,(row.1 j).2))
    row.2.val guess witness.1 witness.2

/-- The same coefficient vectors and threshold must work on all words
of the prescribed length, including invalid circuit codes. -/
def Certifies (n : Nat) (modulus : Coefficients (selectedParityFieldWidth n))
    [Fact (Irreducible (monicCandidate (selectedParityFieldWidth n) modulus))]
    (e : Coefficients (selectedParityFieldWidth n) ≃ Residue modulus) : Prop :=
  ∃ row, ∀ (x : Transcript n) guess, (∃ witness, checkRow A n modulus e row x guess witness = true) ↔
    guess = wordCircuitParity (List.ofFn x)

end

def SelectedAdvice (n : Nat) : Prop :=
  ∃ modulus : Coefficients (selectedParityFieldWidth n), selectedParityModulus n = some modulus ∧
    ∃ irr : Fact (Irreducible (monicCandidate (selectedParityFieldWidth n) modulus)),
    ∃ e : Coefficients (selectedParityFieldWidth n) ≃ Residue modulus,
      (∀ x, e x = quotientValue modulus x) ∧ @Certifies A n modulus irr e

end NPOracle.TodaExistential.Timed.PaddedBatch
