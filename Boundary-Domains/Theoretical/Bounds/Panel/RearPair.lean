import Statement.Bounds.Panel.PanelData
import Theoretical.Foundations.Coefficients.EntryAlgebra
import Theoretical.Foundations.Reader.AxisBases

/-! # Orthogonality and coordinate maps of equal-rank columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem plane_projection (ha : Aᴴ*A = 1) : IsProjection (plane A) := by
  exact ⟨by simp [plane],by rw [plane,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul]⟩

theorem plane_fixed (ha : Aᴴ*A = 1) : plane A * A = A := by
  rw [plane,Matrix.mul_assoc,ha,Matrix.mul_one]

theorem rectangular_orth (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) (h : plane A * plane B = 0) :
    Aᴴ * B = 0 := by
  have e := congrArg (fun M => Aᴴ*M*B) h
  simp only [plane,Matrix.mul_zero,Matrix.zero_mul] at e
  rwa [← Matrix.mul_assoc Aᴴ,← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,hb,Matrix.mul_one] at e

theorem plane_map (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) :
    AxisMap (plane A) (plane B) (B*Aᴴ) := by
  constructor
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc A,hb,
      Matrix.mul_one,plane]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc B Aᴴ,ha,
      Matrix.mul_one,plane]
  · rw [plane,← Matrix.mul_assoc,Matrix.mul_assoc B Aᴴ,ha,Matrix.mul_one]
  · rw [← Matrix.mul_assoc,plane_fixed hb]

end BoundaryDomains.Bounds.Panels
