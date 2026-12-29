import Theoretical.Bounds.Budget.CodeNorm
import Statement.Bounds.ComplexInertia.RetainedSpaces
import Theoretical.Bounds.SharpCharge.SourceRange

/-! # The adjoint of the embedded corner is the compression map -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

open scoped InnerProductSpace

theorem code_inner {A B : Square d} (ha : Aᴴ = A) (hb : Bᴴ = B) :
    ⟪code d A,code d B⟫_ℝ = pair A B := by
  have hi := norm_add_sq_real (code d A) (code d B)
  have hc : (A+B)ᴴ = A+B := by rw [conjTranspose_add,ha,hb]
  rw [← map_add,norm_code_sq hc,norm_code_sq ha,norm_code_sq hb] at hi
  have hv := energy_expand A B 1
  rw [one_smul,one_mul,one_mul] at hv
  linarith

theorem corner_inner (U : Block ℂ d n) (x : Herm n) (y : Herm d) :
    ⟪cornerCode U x,y⟫_ℝ = ⟪x,code n (compress U (unpack d y))⟫_ℝ := by
  have hx := unpack_hermitian x
  have hy := unpack_hermitian y
  have h₁ := code_inner (sandwich_hermitian U hx) hy
  have h₂ := code_inner hx (compress_hermitian U hy)
  rw [code_unpack] at h₁ h₂
  change ⟪code d (sandwich U (unpack n x)),y⟫_ℝ = _
  rw [h₁,h₂]
  change RCLike.re (((U * unpack n x * Uᴴ)ᴴ * unpack d y).trace) =
    RCLike.re (((unpack n x)ᴴ * (Uᴴ*unpack d y*U)).trace)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

end BoundaryDomains.Bounds.Budget
