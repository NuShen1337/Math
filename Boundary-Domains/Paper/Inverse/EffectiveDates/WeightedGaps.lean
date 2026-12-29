import Theoretical.Inverse.EffectiveDates.ZeroGaps

/-! # The two gap identities and the zero limiting gap criterion -/

namespace BoundaryDomains.Effective

open Controller

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem weighted_gaps (hs : OneSeries U.G m ρ T L) :
    (U.u = ∑' i, paymentWeight ρ T L i * (L i).u) ∧
    (U.v = ∑' i, paymentWeight ρ T L i * (L i).v) ∧
    (U.v = 0 ↔ ∀ i, (L i).v = 0) := by
  exact ⟨weighted_u hs,weighted_v hs,weighted_v_zero hs⟩

end BoundaryDomains.Effective
