import Theoretical.Bounds.ComplexInertia.CornerInner

/-! # Exact dimensions and equations for the Hermitian summands -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

open scoped InnerProductSpace

theorem outer_iff (U : Block ℂ d n) (y : Herm d) :
    y ∈ outerSpace U ↔ compress U (unpack d y) = 0 := by
  rw [outerSpace,Submodule.mem_orthogonal]
  constructor
  · intro h
    have hc : code n (compress U (unpack d y)) = 0 := by
      apply ext_inner_left ℝ
      intro x
      rw [inner_zero_right,← corner_inner]
      exact h _ ⟨x,rfl⟩
    rw [← unpack_code (compress_hermitian U (unpack_hermitian y)),hc,map_zero]
  rintro h _ ⟨x,rfl⟩
  rw [corner_inner,h,map_zero,inner_zero_right]

theorem outer_dimension (hi : Uᴴ*U = 1) :
    finrank ℝ (LinearMap.range (cornerCode U)) = n^2 ∧
      finrank ℝ (outerSpace U) = d^2 - n^2 := by
  have hj : Function.Injective (cornerCode U) :=
    (show Function.LeftInverse (fun x => code n (compress U (unpack d x)))
      (cornerCode U) from corner_inverse hi).injective
  have he := (LinearMap.finrank_range_of_inj hj).trans (herm_dim n)
  refine ⟨he,?_⟩
  have hd := (LinearMap.range (cornerCode U)).finrank_add_finrank_orthogonal
  rw [he,herm_dim] at hd
  unfold outerSpace
  omega

end BoundaryDomains.Bounds.Budget
