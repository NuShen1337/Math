import Theoretical.Inverse.StackClock.StackRows
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # The clock columns are contractions over the selected field -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open scoped MatrixOrder

theorem row_norm (h : X*star X+Y*star Y=1) : ‖X‖ ≤ 1 := by
  have hx : X*star X ≤ 1 := le_trans (le_add_of_nonneg_right (mul_star_self_nonneg Y)) h.le
  have he := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg X)).mpr hx
  rw [CStarRing.norm_self_mul_star] at he
  nlinarith

theorem stack_columns (p : ℚ) (F : Coeff) (d n : ℕ) (i : Bool) :
    InBox F ((stack p d n).head i) ∧ InBox F ((stack p d n).tail i) := by
  have h := stack_frame p F d n
  have he := h.rows i i
  simp only [slot,↓reduceIte] at he
  exact ⟨⟨h.upper _,row_norm he⟩,⟨h.lower _,row_norm ((add_comm _ _).trans he)⟩⟩

theorem InBox.scalar (h : InBox F X) (hp : 0 ≤ p) (hp' : p ≤ 1) : InBox F ((p:ℂ) • X) := by
  refine ⟨h.field.smul (F.rational_scalar p),?_⟩
  rw [norm_smul,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by exact_mod_cast hp)]
  exact (mul_le_of_le_one_right (by exact_mod_cast hp) h.small).trans (by exact_mod_cast hp')

theorem stack_box (F : Coeff) (hp : 0 ≤ p) (hp' : p ≤ 1) (d n : ℕ) :
    InBox F (stack p d n).H := by
  induction n with
  | zero => exact .zero _
  | succ n ih => exact (InBox.one _).pair (ih.scalar hp hp')

theorem stack_adj (p : ℚ) (d n : ℕ) : star (stack p d n).H=(stack p d n).H := by
  induction n with
  | zero => exact star_zero _
  | succ n ih => simp only [stack,attach,pair_star,star_one,star_smul,star_ratCast,ih]

end BoundaryDomains.Controller
