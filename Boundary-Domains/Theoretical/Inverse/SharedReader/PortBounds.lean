import Theoretical.Inverse.SharedReader.AxisCharge
import Theoretical.Inverse.Dimension.PolarComplete

/-! # The compressed middle sign agrees with the old map on a large subspace -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Panel.mono (h : Panel D δ K g) (he : δ ≤ x) : Panel D x K g :=
  ⟨h.nonneg.trans he,h.corner,fun p =>
    ⟨(h.rows p).family,(h.rows p).inside,(h.rows p).bound.trans (by gcongr)⟩,h.linked⟩

theorem Panel.compress [Algebra ℂ R] (h : Panel D δ K g) (hp : IsStarProjection P)
    (ha : D.Close δ (first g) P) (hb : D.Close δ (second g) Q) :
    D.Close (54*δ) (middle g * P) (Q * middle g * P) := by
  have hv := ((ha.symm.left (middle g)).trans h.swap).trans (hb.right _)
  have hw := hv.right P
  rw [mul_assoc (middle g),sq hp] at hw
  exact hw.weak (by linarith)

theorem Panel.gram (h : Panel D δ K g) (hp : IsStarProjection P)
    (ha : D.Close δ (first g) P) :
    D.Close (3*δ) (star (middle g*P)*(middle g*P)) P := by
  rw [star_mul,h.middle_sa,sa hp,← mul_assoc,mul_assoc P]
  have hu := (h.middle_sq.right P).trans (ha.symm.left K)
  rw [show K*first g = first g from h.axis_in _] at hu
  have hv := (hu.trans ha).left P
  rw [sq hp,← mul_assoc P] at hv
  exact hv.weak (by linarith)

theorem Panel.complete_map [Algebra ℂ R] (h : Panel D δ K g)
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (he : D.tr P=D.tr Q)
    (ha : D.Close δ (first g) P) (hb : D.Close δ (second g) Q) :
    ∃ U, Between P Q U ∧ D.Close (166*δ) (middle g*first g) U := by
  have hf := h.compress hp ha hb
  have hg := (hf.adj.mul hf).symm.trans (h.gram hp ha)
  obtain ⟨U,hu,ht⟩ := D.polar hp hq he
    (by rw [mul_assoc _ P,sq hp])
    (by rw [← mul_assoc,← mul_assoc,sq hq]) hg
  exact ⟨U,hu,(((ha.left (middle g)).trans hf).trans ht).weak (by linarith)⟩

end BoundaryDomains.Free
