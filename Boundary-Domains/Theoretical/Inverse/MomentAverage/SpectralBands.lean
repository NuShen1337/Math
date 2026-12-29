import Theoretical.Inverse.MomentAverage.RampStep
import Theoretical.Inverse.MomentAverage.SlotComparison

/-! # The height of one step between the two adjacent support projections -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem FiniteFactor.kernel_order (F : FiniteFactor τ)
    (ha : 0 ≤ A) (h : A ≤ B) (hz : B*Y = 0) : A*Y = 0 := by
  have hm := star_left_conjugate_le_conjugate h Y
  rw [mul_assoc (star Y) B,hz,mul_zero] at hm
  have he := le_antisymm hm (star_left_conjugate_nonneg ha Y)
  have hf : star (CFC.sqrt A) * CFC.sqrt A = A := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,CFC.sqrt_mul_sqrt_self A ha]
  have hg : star (CFC.sqrt A * Y) * (CFC.sqrt A * Y) = 0 := by
    rw [star_mul,← mul_assoc, mul_assoc (star Y),hf,he]
  rw [← hf,mul_assoc,F.vanish hg,mul_zero]

theorem FiniteFactor.ramp_order (F : FiniteFactor τ)
    (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hx : X*P = X) (hk : ∀ A, Y*A = 0 → Q*A = 0)
    (hn : 0 ≤ Y) (ho : 0 ≤ X-Y) {δ : ℝ} (hl : X-Y ≤ δ • (1:R))
    (he : Y*(X-Y-δ • (1:R)) = 0) :
    Q ≤ P ∧ δ • Q ≤ X-Y ∧ X-Y ≤ δ • P := by
  have hy' := F.kernel_order hn (sub_nonneg.mp ho) (Y := 1-P) (by rw [mul_sub,hx,mul_one,sub_self])
  have hq' := hk _ hy'
  rw [mul_sub,mul_one,sub_eq_zero] at hq' hy'
  have hs : Q * (X-Y) = δ • Q := by
    have ht := hk _ he
    rwa [mul_sub,mul_smul_comm,mul_one,sub_eq_zero] at ht
  have hs' : (X-Y)*Q = δ • Q := by
    simpa only [star_mul,(IsSelfAdjoint.of_nonneg ho).star_eq,hq.isSelfAdjoint.star_eq,
      star_smul,star_trivial] using congrArg star hs
  refine ⟨(hq.le_iff_mul_eq_left hp).mpr hq'.symm,?_,?_⟩
  · have hb := star_left_conjugate_nonneg ho (1-Q)
    rw [hq.one_sub.isSelfAdjoint.star_eq,sub_mul,one_mul,hs,mul_sub,mul_one,
      sub_mul,hs',smul_mul_assoc,hq.isIdempotentElem.eq,sub_self,sub_zero] at hb
    exact sub_nonneg.mp hb
  have h1 : (X-Y) * P = X-Y := by rw [sub_mul,hx,← hy']
  have h2 : P * (X-Y) = X-Y := by
    simpa only [star_mul,(IsSelfAdjoint.of_nonneg ho).star_eq,
      hp.isSelfAdjoint.star_eq] using congrArg star h1
  have hb := star_left_conjugate_le_conjugate hl P
  rwa [hp.isSelfAdjoint.star_eq,h2,h1,mul_smul_comm,mul_one,smul_mul_assoc,
    hp.isIdempotentElem.eq] at hb

end BoundaryDomains.Tracial
