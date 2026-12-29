import Theoretical.Bounds.RankFace.RelativeBound

/-! # The upper bound on the kernel of the retained block -/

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

theorem kernel_compression {Q : Square k} {Z : Block ℂ n k}
    (hx : 0 ≤ X) (hu : X ≤ (p/2) • (1 : Square d)) (hp : 0 < p)
    (hk : X*B*Q = 0) (hq : IsProjection Q)
    (hl : (B-U*Z)ᴴ*(B-U*Z) ≤ (1/p) • (1 : Square k)) :
    (U*Z*Q)ᴴ*X*(U*Z*Q) ≤ (1/2:ℝ) • Q := by
  let D := (B-U*Z)*Q
  have he : X*D = -(X*(U*Z*Q)) := by
    unfold D
    rw [Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc X B,hk,zero_sub]
  have he' : Dᴴ*X = -((U*Z*Q)ᴴ*X) := by
    simpa only [conjTranspose_mul,conjTranspose_neg,hx.posSemidef.isHermitian.eq]
      using congrArg conjTranspose he
  have hg : Dᴴ*X*D = (U*Z*Q)ᴴ*X*(U*Z*Q) := by
    rw [he',Matrix.neg_mul,Matrix.mul_assoc,he,Matrix.mul_neg,neg_neg,← Matrix.mul_assoc]
  have ha : Dᴴ*D ≤ (1/p) • Q := by
    have hh := Flow.compress_le hl Q
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hq.hermitian,hq.idem] at hh
    unfold D
    rw [conjTranspose_mul,hq.hermitian,← Matrix.mul_assoc _ (B-U*Z) Q,
      Matrix.mul_assoc Q (B-U*Z)ᴴ]
    exact hh
  have hv := Flow.compress_le hu D
  rw [hg,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hv
  apply hv.trans
  have hf := smul_le_smul_of_nonneg_left ha (show 0 ≤ p/2 by positivity)
  rwa [smul_smul,show p/2*(1/p) = 1/2 by field_simp] at hf

end BoundaryDomains.Bounds.Budget
