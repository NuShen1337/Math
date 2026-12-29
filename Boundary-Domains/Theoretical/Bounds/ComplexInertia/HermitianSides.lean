import Theoretical.Bounds.ComplexInertia.CornerDimensions

/-! # The retained and complementary Hermitian equations in ambient coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

theorem compression_sandwich (U : Block ℂ d n) (Y : Square d) :
    sandwich U (compress U Y) = U*Uᴴ*Y*(U*Uᴴ) := by
  change U*(Uᴴ*Y*U)*Uᴴ = _
  simp only [Matrix.mul_assoc]

theorem complementary_side (hi : Uᴴ*U = 1) (y : Herm d) :
    y ∈ outerSpace U ↔ U*Uᴴ*unpack d y*(U*Uᴴ) = 0 := by
  rw [outer_iff,← compression_sandwich]
  refine ⟨fun h => by rw [h,map_zero],fun h => ?_⟩
  have hc := congrArg (compress U) h
  rw [map_zero] at hc
  let Y := compress U (unpack d y)
  change Uᴴ*(U*Y*Uᴴ)*U = 0 at hc
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,Matrix.mul_assoc,hi,
    Matrix.mul_one] at hc
  exact hc

theorem retained_side (hi : Uᴴ*U = 1) (y : Herm d) :
    y ∈ LinearMap.range (cornerCode U) ↔ U*Uᴴ*unpack d y*(U*Uᴴ) = unpack d y := by
  rw [← compression_sandwich]
  constructor
  · rintro ⟨x,rfl⟩
    change sandwich U (compress U (unpack d (code d (sandwich U (unpack n x))))) =
      unpack d (code d (sandwich U (unpack n x)))
    rw [unpack_code (sandwich_hermitian U (unpack_hermitian x))]
    have h : compress U (sandwich U (unpack n x)) = unpack n x := by
      change Uᴴ*(U*unpack n x*Uᴴ)*U = _
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,Matrix.mul_assoc,hi,
        Matrix.mul_one]
    rw [h]
  intro h
  refine ⟨code n (compress U (unpack d y)),?_⟩
  change code d (sandwich U (unpack n (code n (compress U (unpack d y))))) = _
  rw [unpack_code (compress_hermitian U (unpack_hermitian y)),h,code_unpack]

end BoundaryDomains.Bounds.Budget
