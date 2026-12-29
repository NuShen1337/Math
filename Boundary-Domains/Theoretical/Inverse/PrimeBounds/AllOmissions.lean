import Theoretical.Inverse.PrimeBounds.TwoOmissions

/-! # The common product threshold for any two omitted periods -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

theorem common_product (hp : 0 < p) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, 0 < t →
      log (10*Real.pi/t) ≤ (L:ℝ)/2-log (6*(p:ℝ))-2*log L →
      ∀ D : Finset ℕ, D.card ≤ 2 →
        10*Real.pi/((↑(∏ m ∈ pool p L \ D,m):ℝ)) ≤ t := by
  filter_upwards [theta_half] with L hL
  intro t ht hlt D hd
  have hm : (0:ℝ)< ↑(∏ m ∈ pool p L \ D,m) := by exact_mod_cast remaining_positive p L D
  rw [div_le_iff₀ hm,mul_comm t,← div_le_iff₀ ht,← log_le_log_iff (by positivity) hm]
  linarith only [hL,hlt,drop_two hp D hd L]

end BoundaryDomains.Phase
