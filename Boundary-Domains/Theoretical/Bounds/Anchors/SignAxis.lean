import Statement.Bounds.Anchors.AnchorData

/-! # How a signed pair converts a scalar Gram error to a squared length error -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

theorem sign_sq (i : Bool) : (sign i)^2 = 1 := by cases i <;> norm_num [sign]

theorem sign_abs (i : Bool) : |sign i| = 1 := by cases i <;> norm_num [sign]

theorem scaled_norm (b : ℝ) {u : Space d} (hu : ‖u‖ = 1) (i : Bool) :
    ‖(sign i*b) • u‖^2 = b^2 := by
  rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_mul,sign_abs,one_mul,sq_abs]

theorem signed_length (b : ℝ) {u v : Space d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (i j : Bool) :
    ‖(sign i*b) • u - (sign j*b) • v‖^2 =
      2*b^2*(1-sign i*sign j*⟪u,v⟫_ℝ) := by
  rw [norm_sub_sq_real,scaled_norm _ hu,scaled_norm _ hv,real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem change_target {A : Chart V B} {Y : Points V B m} {t x : ℝ} {v w : V} {i j : Bool}
    (he : ‖Y.data v i-Y.data w j‖^2 = target A b x v w i j) :
    change A b Y t v w i j = -2*b^2*sign i*sign j*(x-t) := by
  rw [change,he,target,target]
  ring

theorem abs_change (b : ℝ) (i j : Bool) (x : ℝ) :
    |-2*b^2*sign i*sign j*x| = 2*b^2*|x| := by
  simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg b),
    sign_abs,mul_one]

end BoundaryDomains.Bounds.Anchor
