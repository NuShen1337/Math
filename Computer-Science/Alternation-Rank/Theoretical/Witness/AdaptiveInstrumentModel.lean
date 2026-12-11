import Theoretical.Quantum.OrderedAdversaryModel

open scoped BigOperators

namespace NPOracle.QuantumQuery

/-- A finite quantum instrument, with the output of each outcome map
left subnormalized. The squared norms give the outcome probabilities. -/
structure FiniteInstrument (E B C : Type) [Fintype E] [Fintype B] [Fintype C] where
  branch : E → EuclideanSpace ℂ B →ₗ[ℂ] EuclideanSpace ℂ C
  complete : ∀ x, ∑ e, ‖branch e x‖ ^ 2 = ‖x‖ ^ 2

/-- Each completed batch is followed by an instrument. Query addresses and
instruments may depend on every prior measured outcome. -/
structure InstrumentPhasePlan (E B : Type) [Fintype E] [Fintype B] (a : Nat)
    (width : Nat → Nat) where
  initial : EuclideanSpace ℂ B
  initial_unit : ‖initial‖ = 1
  cuts : (t : Nat) → (Fin t → E) → B → List (ThresholdPhase a)
  bounded : ∀ t h b, (cuts t h b).length ≤ width t
  measure : (t : Nat) → (Fin t → E) → FiniteInstrument E B B
  output : (t : Nat) → (Fin t → E) → B → Bool

namespace InstrumentPhasePlan

variable {E B : Type} [Fintype E] [Fintype B] {a : Nat} {width : Nat → Nat}

/-- Unnormalized branch amplitudes. The branch probability stays in the norm,
so this also defines continuations along outcomes of probability zero. -/
def amplitude (P : InstrumentPhasePlan E B a width) (i : Fin (a + 1)) :
    (t : Nat) → (Fin t → E) → EuclideanSpace ℂ B
  | 0, _ => P.initial
  | t + 1, h =>
      let past := Fin.init h
      (P.measure t past).branch (h (Fin.last t))
        (phaseState (fun b => batchPhaseWord (P.cuts t past b) i) (P.amplitude i t past))

/-- The probability of a joint event on measurement history and final basis output. -/
noncomputable def historyProbability (P : InstrumentPhasePlan E B a width) (t : Nat)
    (i : Fin (a + 1)) (event : (Fin t → E) → B → Prop) : ℝ :=
  ∑ h : Fin t → E, NPOracle.eventProbability (event h) (P.amplitude i t h)

end InstrumentPhasePlan

end NPOracle.QuantumQuery
