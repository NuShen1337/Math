import Statement
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

namespace NPOracle

variable {labels marks : Nat}

/-- The possible secrets after the actual oracle at one state has been observed. -/
def ObservedWitnesses (active : Fin labels → Prop) (original : Witnesses labels marks) :=
  { z : Witnesses labels marks // ∀ i, active i → z i = original i }

noncomputable instance (active : Fin labels → Prop) (z₀ : Witnesses labels marks) :
    Fintype (ObservedWitnesses active z₀) := by
  classical
  unfold ObservedWitnesses
  exact Fintype.ofFinite _

noncomputable def eventCount (α : Type) [Fintype α] (P : α → Prop) : Nat := by
  classical
  exact ((Finset.univ : Finset α).filter P).card

noncomputable def uniformPrior (Ω : Type) [Fintype Ω] (_ : Ω) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹

end NPOracle
