import Statement.Bounds.BasisChange.EdgeRotation

/-! # Frame changes preserve the orthogonal corner projection -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

theorem sandwich_rotation (U : Block ℂ d n) (R : Square n) (A : Square n) :
    sandwich (U*R) A = sandwich U (R*A*Rᴴ) := by
  change U*R*A*(U*R)ᴴ = U*(R*A*Rᴴ)*Uᴴ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem rotation_corner (hr : R*Rᴴ = 1) (U : Block ℂ d n) (A : Square d) :
    sandwich (U*R) (compress (U*R) A) = sandwich U (compress U A) := by
  rw [sandwich_rotation]
  have hc : R*compress (U*R) A*Rᴴ = compress U A := by
    change R*((U*R)ᴴ*A*(U*R))*Rᴴ = Uᴴ*A*U
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rᴴ,hr,Matrix.one_mul,Matrix.mul_one]
  rw [hc]

theorem frame_change {A B : Block ℂ d n} (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1)
    (he : A*Aᴴ = B*Bᴴ) : ∃ R : Square n, Rᴴ*R = 1 ∧ R*Rᴴ = 1 ∧ B = A*R := by
  refine ⟨Aᴴ*B,?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc A,he,Matrix.mul_assoc B,hb,Matrix.mul_one,hb]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc B,← he,Matrix.mul_assoc A,ha,Matrix.mul_one,ha]
  rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,hb,Matrix.mul_one]

end BoundaryDomains.Bounds.Budget
