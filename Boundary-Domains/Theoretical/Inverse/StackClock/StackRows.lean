import Theoretical.Inverse.StackClock.StackColumns

/-! # Each new layer preserves the two column identities and the row equations -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {W : Split (Square d)}

theorem FrameRules.attach_rows (h : FrameRules F W) (p : ℚ) (i j : Bool) :
    (attach W p).head i*star ((attach W p).head j)+
    (attach W p).tail i*star ((attach W p).tail j) = slot (Square (d+d)) i j := by
  have he := h.rows i j
  simp only [Matrix.star_eq_conjTranspose] at he
  cases i <;> cases j <;>
    simp only [attach,Bool.false_eq_true,↓reduceIte,quad_star,quad_product,qadd,conjTranspose_one,
      conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,
      zero_add,add_zero,he,slot,quad_one,qzero]
  all_goals simp [slot] at he ⊢
  all_goals exact qzero _

theorem FrameRules.next (h : FrameRules F W) (p : ℚ) : FrameRules F (attach W p) := by
  constructor
  · intro i
    cases i
    · exact quad_field (Entries.one _) (Entries.zero _) (Entries.zero _) (Entries.zero _)
    · exact quad_field (Entries.zero _) (Entries.one _) (Entries.zero _) (Entries.zero _)
  · intro i
    exact quad_field (Entries.zero _) (Entries.zero _) (h.upper _) (h.lower _)
  · rw [← pair_one d d,top_pull]
  · rw [← pair_one d d,bottom_pull,h.left,h.right,h.first,h.second]
    rfl
  · rw [← pair_one d d,top_cross]
  · rw [← pair_one d d,bottom_cross]
  · exact h.attach_rows p

theorem stack_frame (p : ℚ) (F : Coeff) (d n : ℕ) :
    FrameRules F (stack p d n) := by
  induction n with
  | zero =>
    constructor
    · intro i; cases i; exact Entries.one _; exact Entries.zero _
    · intro i; cases i; exact Entries.zero _; exact Entries.one _
    · simp [stack,pull]
    · simp [stack,pull]
    · simp [stack,mixed]
    · simp [stack,mixed]
    · rintro (_|_) (_|_) <;> simp [stack,slot]
  | succ n ih => exact ih.next p

end BoundaryDomains.Controller
