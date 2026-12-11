import Theoretical.Hierarchy.Toda.TodaBatchAdviceModel
import Theoretical.Hierarchy.Advice.RawParityAdviceModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue BinaryIrreducible BatchAdvice RawParityWitnessVerifierTM OracleDecision

attribute [local irreducible] selectedParityFieldWidth parityConstraints parityTailWidth

/-- The modulus is determined by the search, and every coefficient
vector must map to its actual quotient value. Neither is advice. -/
structure FieldEncoding (n : Nat) where
  m : Coefficients (selectedParityFieldWidth n)
  found : selectedParityModulus n = some m
  irr : Fact (Irreducible (monicCandidate (selectedParityFieldWidth n) m))
  e : Coefficients (selectedParityFieldWidth n) ≃ Residue m
  he : ∀ x, e x = quotientValue m x

noncomputable section
variable (A : PolynomialSATBatchDecision)

def rowBits (n : Nat) :=
  let h := selectedParityFieldWidth n
  let k := adviceTapeCount n (positions A n)
  k * (n * h + parityRepeats n h * A.coins.eval (limit n)) + k * positions A n

def evidenceBits (n : Nat) :=
  adviceTapeCount n (positions A n) * positions A n * (1 + width A (limit n))

abbrev LengthIndex (length : Nat) := Fin (wordParityQueryLengthBound length + 1)

abbrev Advice (length : Nat) := (i : LengthIndex length) → Row A i.val

abbrev ProofTable (length : Nat) := (i : LengthIndex length) → Evidence A i.val

def adviceBits (length : Nat) := ∑ i : LengthIndex length, rowBits A i.val

def proofBits (length : Nat) := ∑ i : LengthIndex length, evidenceBits A i.val

def addressIndex {length : Nat} (w : ParityAdviceAddress length) : LengthIndex length :=
  ⟨w.val.length,Nat.lt_succ_of_le w.property⟩

variable (F : ∀ n, FieldEncoding n)

def verify {length : Nat} (a : Advice A length) (w : ParityAdviceAddress length)
    (guess : Bool) (p : ProofTable A length) : Bool :=
  let i := addressIndex w
  let f := F i.val
  @checkRow A i.val f.m f.irr f.e (a i) w.val.get guess (p i)

def rounds (length : Nat) := rawParityFixedTapeCount length (adviceBits A length)

/-- A candidate table must have no conflicting certificates at any
address the checker can reach. Other addresses are never consulted. -/
def Checked {length : Nat} (tapes : Fin (rounds A length) → ParityAdviceTape length)
    (w : ParityAdviceAddress length) (guess : Bool) : Prop :=
  ∃ a : Advice A length, NoConflictingAnswers (verify A F a) ∧
    (∃ p, verify A F a w guess p = true) ∧
    ∀ j, CertifiedOutput (verify A F a) (boundedParityDecision length w (tapes j)) true

end

end NPOracle.TodaExistential.Timed.PaddedBatch
