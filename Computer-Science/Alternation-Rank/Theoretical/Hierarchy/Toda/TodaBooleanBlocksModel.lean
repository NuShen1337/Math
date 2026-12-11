import Theoretical.Hierarchy.Toda.TodaDecodeModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue

/-- One polynomial fixes all three widths. The suffix outside a block's
actual width is ignored, for all settings of those unused bits. -/
structure Layout (A : PolynomialSATBatchDecision) where
  size : Polynomial Nat
  fixed : ∀ n, fixedBits A n ≤ size.eval n
  first : ∀ n, claimBits A n ≤ size.eval n
  second : ∀ n, challengeBits A n ≤ size.eval n

namespace Layout

variable {A : PolynomialSATBatchDecision} (D : Layout A) (F : ∀ m, FieldEncoding m)

abbrev Block (n : Nat) := Transcript (D.size.eval n)

def target {n : Nat} (w : BoundedWord n) : ParityAdviceAddress n :=
  ⟨w.val,w.property.trans (Nat.le_add_right _ _)⟩

noncomputable def test {n : Nat} (t : D.Block n) (w : BoundedWord n) (b : Bool)
    (u v : D.Block n) : Bool :=
  passes A F (Decode.front (D.fixed n) (Decode.tapes A n) t) (target w) b
    (Decode.front (D.first n) (Decode.claim A n) u)
    (Decode.front (D.second n) (Decode.challenge A n) v)

def Correct (n : Nat) (t : D.Block n) : Prop :=
  ∀ w : BoundedWord n, ∀ b : Bool,
    ((∃ u, ∀ v, D.test F t w b u v = true) ↔ b = wordCircuitParity w.val) ∧
    ((∀ u, ∃ v, D.test F t w (!b) u v = false) ↔ b = wordCircuitParity w.val)

end Layout

end NPOracle.TodaExistential.Timed.PaddedBatch
