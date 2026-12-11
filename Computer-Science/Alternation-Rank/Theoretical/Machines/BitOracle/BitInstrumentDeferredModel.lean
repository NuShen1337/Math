import Theoretical.Witness.AdaptiveInstrumentModel
import Theoretical.Quantum.ResponsePhaseModel

open scoped BigOperators

namespace NPOracle.QuantumQuery

/-- A fixed-width bit-query protocol with finite intermediate outcomes.
The layout and the Kraus instrument at each stage may depend on all
previous measured outcomes. -/
structure InstrumentBitPlan (E B : Type) [Fintype E] [Fintype B] (a : Nat)
    (width : Nat → Nat) where
  initial : EuclideanSpace ℂ B
  initial_unit : ‖initial‖ = 1
  batch : (t : Nat) → (Fin t → E) → Batch (Fin (a + 2)) B (width t)
  measure : (t : Nat) → (Fin t → E) → FiniteInstrument E B B
  output : (t : Nat) → (Fin t → E) → B → Bool

namespace InstrumentBitPlan

variable {E B : Type} [Fintype E] [Fintype B] {a : Nat} {width : Nat → Nat}

def amplitude (P : InstrumentBitPlan E B a width) (i : Fin (a + 1)) :
    (t : Nat) → (Fin t → E) → EuclideanSpace ℂ B
  | 0, _ => P.initial
  | t + 1, h =>
      let past := Fin.init h
      (P.measure t past).branch (h (Fin.last t))
        ((P.batch t past).bitState (thresholdAnswer i) (P.amplitude i t past))

noncomputable def historyProbability (P : InstrumentBitPlan E B a width) (t : Nat)
    (i : Fin (a + 1)) (event : (Fin t → E) → B → Prop) : ℝ :=
  ∑ h : Fin t → E, eventProbability (event h) (P.amplitude i t h)

end InstrumentBitPlan

end NPOracle.QuantumQuery
