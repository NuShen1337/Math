import Theoretical.Bounds.EdgeColors.Orientation

/-! # The signed square root contributes opposite products at the endpoints -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable [Fintype V] {u v : V} {e : ↥(edges G)}

theorem amp_square (hd : deltaOK G δ) (hh : 0 ≤ h) (he : e ∈ incident G u) :
    (amp δ h u e)^2 = h * δ u (other e u) / 4 := by
  have ha := (soft_iff.mp (side e).1).1
  have h₀ := (hd _ _ ha).1
  have hs := Real.sq_sqrt (show 0 ≤ h * δ e.val.1 e.val.2 / 4 by positivity)
  rcases incident_iff.mp he with rfl|rfl
  · simpa [amp,other] using hs
  · simpa [amp,other,distinct e,(hd _ _ ha).2.1] using hs

theorem amp_across (huv : u ≠ v) (hu : e ∈ incident G u) (hv : e ∈ incident G v) :
    amp δ h v e = -amp δ h u e := by
  rcases ends hu with ⟨ha,hb⟩|⟨ha,hb⟩
  · simp [amp,ha,huv]
  · rw [(across huv hu).mp hv] at ha
    simp [amp,ha,huv.symm]

end BoundaryDomains.Bounds.Bridge
