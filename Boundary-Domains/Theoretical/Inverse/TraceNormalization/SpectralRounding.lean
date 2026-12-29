import Theoretical.Inverse.TraceNormalization.StripApproximation

/-! # Integer spectral strips give a dimension-free error of at most one -/

noncomputable section
namespace BoundaryDomains.RankRing

open Tracial Filter Topology
open scoped Classical ComplexOrder ComplexStarModule CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
variable {τ : R → ℂ} {A B P Q : R}

variable {σ : R →+ ℂ}

theorem rounded_projection_error (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (hpos : ∀ a, 0 ≤ (σ (star a*a)).re)
    (hp : ∀ p, IsStarProjection p → (σ p).re = (τ p).re) (n : ℕ)
    (ha : 0 ≤ A) (hb : ‖A‖ ≤ n) (hP : IsStarProjection P) (he : A*P = A) :
    |(σ A).re - (τ A).re| ≤ (τ P).re := by
  induction n generalizing A P with
  | zero =>
    have hz := F.normalized 0
    rw [map_zero] at hz
    have h₀ : A = 0 := norm_le_zero_iff.mp (by simpa using hb)
    have ht := F.nonneg P
    rw [squareTwo,hP.isSelfAdjoint.star_eq,hP.isIdempotentElem.eq] at ht
    simpa only [h₀,map_zero,hz,sub_self,abs_zero] using ht
  | succ n ih =>
    obtain ⟨Q,hQ,hf,hl,hu⟩ := strip_sandwich F hn ha hP he
    have h₁ := step_error F hpos (hp P hP) (hp Q hQ) hl hu
    have hn' : ‖aboveCut A 0‖ ≤ n := above_unit_norm (by simpa using hb)
    have h₂ := ih (aboveCut_nonneg A 0) hn' hQ hf
    rw [← unit_spectral_split ha,map_add,F.additive,Complex.add_re,Complex.add_re,
      add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (sub_add_cancel _ _))

theorem positive_re_agrees (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (hpos : ∀ a, 0 ≤ (σ (star a*a)).re)
    (hp : ∀ p, IsStarProjection p → (σ p).re = (τ p).re) (ha : 0 ≤ A) :
    (σ A).re = (τ A).re := by
  by_contra hne
  have he := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / |(σ A).re - (τ A).re|)
  rw [div_lt_iff₀ he] at hk
  obtain ⟨n,hb⟩ := exists_nat_gt ‖k • A‖
  have h := rounded_projection_error F hn hpos hp n (nsmul_nonneg ha k) hb.le
    (IsStarProjection.one R) (mul_one _)
  have hv := F.normalized 1
  rw [map_one] at hv
  have hs : τ (k • A) = (k:ℂ) * τ A := by rw [← Nat.cast_smul_eq_nsmul ℂ,F.linear]
  rw [hv,Complex.one_re,hs,map_nsmul,← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul,
    ← Complex.sub_re,← mul_sub,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Complex.sub_re,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ k)] at h
  exact hk.not_ge h

end BoundaryDomains.RankRing
