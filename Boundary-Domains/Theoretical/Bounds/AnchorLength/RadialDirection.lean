import Statement.Bounds.AnchorLength.LengthData
import Theoretical.Bounds.Anchors.DirectFrame
import Theoretical.Bounds.Anchors.Reflected
import Theoretical.Bounds.Compression.Anchors

/-! # The sign pair converts radial contraction into nonnegative squared change -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ} {A : Chart V B}

theorem radial_change (Y : Points V B m) (v w : V) {θ : ℝ}
    (hy : ∀ i j, ‖Y.data v i-Y.data w j‖^2 = target A b (θ*M v w) v w i j) :
    change A b Y (M v w) v w (radialSigns M v w).1 (radialSigns M v w).2 =
      2*b^2*(1-θ)*|M v w| := by
  rw [change_target (hy _ _)]
  by_cases h : M v w < 0
  · simp [radialSigns,sign,h,abs_of_neg h]
    ring
  · simp [radialSigns,sign,h,abs_of_nonneg (not_lt.mp h)]
    ring

theorem radial_band (Y : Points V B m) (v w : V) {θ a : ℝ} (hm : |M v w| ≤ 1)
    (hθ : θ ∈ Set.Icc (1-a) 1)
    (hy : ∀ i j, ‖Y.data v i-Y.data w j‖^2 = target A b (θ*M v w) v w i j) :
    change A b Y (M v w) v w (radialSigns M v w).1 (radialSigns M v w).2 ∈
      Set.Icc 0 (2*b^2*a) := by
  rw [radial_change Y v w hy]
  have hl : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2
  have hu : 1-θ ≤ a := by linarith [hθ.1]
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity) hm).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))⟩

theorem radial_length {x y a : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hc : y^2-x ∈ Set.Icc 0 a) :
    y ∈ Set.Icc (Real.sqrt x) ((1+a)*Real.sqrt x) := by
  have ha : 0 ≤ a := hc.1.trans hc.2
  have hz : 0 ≤ x := zero_le_one.trans hx
  apply one_sided_length (δ := a/2) (Real.one_le_sqrt.mpr hx) hy ha (by linarith)
  rw [Real.sq_sqrt hz,abs_le]
  constructor <;> linarith [hc.1,hc.2]

end BoundaryDomains.Bounds.Anchor
