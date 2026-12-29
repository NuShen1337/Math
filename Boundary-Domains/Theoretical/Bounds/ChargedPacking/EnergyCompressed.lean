import Theoretical.Bounds.ChargedPacking.InjImage

/-! # A rank bound from the Frobenius energy of the compressed correction -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}

theorem energy_defect {R A : Square n} (hr : IsProjection R)
    (he : (R*A).trace.re ≤ -(R.rank:ℝ)/2) : (R.rank:ℝ) ≤ 4*energy A := by
  have hn := energy_nonneg (A+(1/2:ℝ) • R)
  rw [energy_expand,pair_comm,projection_energy hr] at hn
  have hp : pair R A = (R*A).trace.re := by rw [pair,hr.hermitian]; rfl
  rw [hp] at hn
  linarith

theorem compressed_loss {Z : Block ℂ n k} {Q : Square k}
    (hi : Uᴴ*U = 1) (hz : Zᴴ*Z = 1) (hq : IsProjection Q)
    (he : (U*Z*Q)ᴴ*X*(U*Z*Q) ≤ (1/2:ℝ) • Q) :
    (Q.rank:ℝ) ≤ 4*energy (compress U (X-1)) := by
  obtain ⟨hr,hr'⟩ := image_projection hz hq
  rw [← hr']
  apply energy_defect hr
  have ht := trace_mono he
  rw [Matrix.trace_smul,hq.trace_eq_rank,Complex.smul_re,Complex.natCast_re,
    smul_eq_mul] at ht
  have hc : ((U*Z*Q)ᴴ*X*(U*Z*Q)).trace = ((Z*Q*Zᴴ)*(Uᴴ*X*U)).trace := by
    rw [trace_mul_comm,← Matrix.mul_assoc,conjTranspose_mul,conjTranspose_mul,
      hq.hermitian,← Matrix.mul_assoc,Matrix.mul_assoc (U*Z) Q Q,hq.idem]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [hc] at ht
  have hm : compress U (X-1) = Uᴴ*X*U - 1 := by
    change Uᴴ*(X-1)*U = _
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hi]
  rw [hm,Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,hr.trace_eq_rank,hr',
    Complex.sub_re,Complex.natCast_re]
  linarith

end BoundaryDomains.Bounds.Budget
