import Theoretical.Bounds.Reserve.InputRange
import Theoretical.Bounds.EdgeColors.TagNorm

/-! # Why a soft error cannot contract either sign of the distance -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable {g : V → Space d} {z : V → Space q} {c : V → Fin χ} {A : Fin p → Space (p-1)}

theorem raised_test (hh : 0 ≤ h) (hp : reserve p ≤ 1/2) (ha : simplexForm A)
    (hg : Gram (fun u v => v ∈ G.adj u) M δ g) (hz : ∀ v, ‖z v‖^2 ≤ reserve p / 2)
    {u v : V} (hv : v ∈ G.adj u) (hc : c u ≠ c v) (hm : |M u v| ≤ 1)
    (he : h * δ u v ≤ 2 * ε u v) (ht : ⟪z u,z v⟫_ℝ = -(h * δ u v / 4)) (i j : Label p) :
    between h (M u v) i.1 j.1 ≤ ‖raised g z c A h u i - raised g z c A h v j‖^2 ∧
    ‖raised g z c A h u i - raised g z c A h v j‖^2 ≤ (1+ε u v)^2 * between h (M u v) i.1 j.1 := by
  rw [raised_between hh hp ha hg.1 hz hc,ht]
  apply length_interval (t := sign i.1 * sign j.1 * (⟪g u,g v⟫_ℝ - M u v))
    (between_range hh hm _ _).1 _ _ hh he
  · unfold between
    ring
  · simpa [abs_mul,sign_abs] using hg.2 u v hv

theorem move_points {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (T : Z ≃ₗᵢ[ℝ] Space m) (x y : Z) : ‖T x - T y‖ = ‖x-y‖ := by
  rw [← map_sub,T.norm_map]

end BoundaryDomains.Bounds.Bridge
