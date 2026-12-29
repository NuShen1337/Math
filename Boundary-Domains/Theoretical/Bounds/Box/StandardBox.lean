import Theoretical.Bounds.Box.BoxBasis

/-! # A standard partition indexed by an arbitrary finite set -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

theorem tag_box [Fintype I] (e : I × Fin s ≃ Fin d) (F : Coeff) : Box F (tag e) := by
  constructor
  · intro i x y
    simp only [tag,of_apply]
    split
    · exact F.one
    · exact F.zero
  · intro i j
    ext a b
    rw [Matrix.mul_apply]
    simp only [tag,conjTranspose_apply,Matrix.of_apply,apply_ite star,star_one,star_zero,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Equiv.apply_eq_iff_eq,
      Prod.mk.injEq]
    by_cases h : i = j <;> simp [h,Matrix.one_apply]
  · simpa using (Fintype.card_congr e).symm

theorem standard_frame [Fintype I] (s : ℕ) (F : Coeff) :
    ∃ Z : I → Block ℂ (Fintype.card I * s) s, Box F Z := by
  exact ⟨_,tag_box (Fintype.equivOfCardEq (by simp)) F⟩

end BoundaryDomains.Bounds.Panels
