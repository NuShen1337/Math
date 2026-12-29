import Theoretical.Inverse.OrderWindow.ExactHeight

/-! # Odd quotients require an error bounded away from zero -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Clock
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {L : Curve}
  {F : Coeff} {z c C : ℝ} {d j Q : ℕ}

theorem odd_profile (L : Curve) (hd : 0 < d) (ho : ¬ 2 ∣ d) : L.profile (11*d) = 1 := by
  rw [profile_multiple]
  exact le_antisymm (window_le_one _ hd) (le_of_not_gt fun h => ho (window_even h))

theorem odd_unbounded (L : Curve) (b : ℕ) :
    ∃ d : ℕ, b < d ∧ ¬2 ∣ d ∧ L.profile (11*d) = 1 := by
  refine ⟨2*b+1,by omega,by omega,?_⟩
  exact odd_profile L (by omega) (by omega)

end BoundaryDomains.Joint
