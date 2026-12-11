import Theoretical.Machines.BitOracle.BitInstrumentDeferredModel

open scoped BigOperators

namespace NPOracle.QuantumQuery

/-- A measured bit-query protocol whose next batch width can depend on
the outcomes observed so far. -/
structure VariableInstrumentBitPlan (E B : Type) [Fintype E] [Fintype B] (a : Nat) where
  initial : EuclideanSpace ℂ B
  initial_unit : ‖initial‖ = 1
  width : (t : Nat) → (Fin t → E) → Nat
  batch : (t : Nat) → (h : Fin t → E) → Batch (Fin (a + 2)) B (width t h)
  measure : (t : Nat) → (Fin t → E) → FiniteInstrument E B B
  output : (t : Nat) → (Fin t → E) → B → Bool

namespace VariableInstrumentBitPlan

variable {E B : Type} [Fintype E] [Fintype B] {a : Nat}

/-- The total paid cost along a complete sequence of measurement outcomes. -/
def pathBudget (P : VariableInstrumentBitPlan E B a) {r : Nat} (h : Fin r → E) : Nat :=
  ∑ t : Fin r, P.width t.val (fun j => h (j.castLE t.isLt.le))

def amplitude (P : VariableInstrumentBitPlan E B a) (i : Fin (a + 1)) :
    (t : Nat) → (Fin t → E) → EuclideanSpace ℂ B
  | 0, _ => P.initial
  | t + 1, h =>
      let past := Fin.init h
      (P.measure t past).branch (h (Fin.last t))
        ((P.batch t past).bitState (thresholdAnswer i) (P.amplitude i t past))

noncomputable def historyProbability (P : VariableInstrumentBitPlan E B a) (t : Nat)
    (i : Fin (a + 1)) (event : (Fin t → E) → B → Prop) : ℝ :=
  ∑ h : Fin t → E, eventProbability (event h) (P.amplitude i t h)

end VariableInstrumentBitPlan

end NPOracle.QuantumQuery
