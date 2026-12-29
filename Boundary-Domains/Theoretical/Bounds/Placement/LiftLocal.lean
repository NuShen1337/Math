import Theoretical.Bounds.Placement.FieldMask

/-! # Closure of the single-prime condition under adjoints and multiplication -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem localized.star (h : localized p P) : localized p Pᴴ := by
  intro i j
  obtain ⟨a,ha,he⟩ := h j i
  exact ⟨a,ha,by simp [he]⟩

theorem localized.mul (h : localized p P) (g : localized p Q) : localized p (P*Q) := by
  intro i j
  choose x hx he using fun l => h i l
  choose y hy hg using fun l => g l j
  refine ⟨∑ l, x l*y l,Congruence.local_sum (fun l => (hx l).mul (hy l)),?_⟩
  simp only [Matrix.mul_apply,he,hg,Complex.ofReal_sum,Complex.ofReal_mul]

theorem localized.square (h : localized p (shrink k M)) : localized p (normalizedSquare k M) := by
  exact h.mul h.star

end BoundaryDomains.Bounds.Capacity
