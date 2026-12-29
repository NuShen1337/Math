import Theoretical.Inverse.SharedReader.SwapEvents

/-! # Trace comparison from rank distance, with no norm losses -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Panel.charge (h : Panel D δ K g) (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (he : K*P=P) (hv : D.Close (52*δ) (middle g*P) (Q*middle g)) :
    D.tr P ≤ D.tr Q + 53*δ := by
  have hu := h.middle_sq.symm.right P
  rw [he,mul_assoc] at hu
  have hr := hu.trans (hv.left _)
  rw [← D.rank_proj hp,← D.rank_proj hq]
  refine (D.rank_diff _ (middle g*(Q*middle g))).trans ?_
  exact add_le_add ((D.rank_mul _ _).trans (D.rank_right _ _)) (hr.weak (by linarith))

theorem Panel.distance [Algebra ℂ R] (h : Panel D δ K g) :
    |D.tr (first g)-D.tr (second g)| ≤ 53*δ := by
  have hr := (h.rows .r₁).family
  have hp : IsStarProjection (first g) := hr.proj _
  have hq : IsStarProjection (second g) := hr.proj _
  have ha := h.charge hp hq (h.axis_in _) h.swap
  have hb := h.charge hq hp (h.axis_in _) h.swap_back
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end BoundaryDomains.Free
