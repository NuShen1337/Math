import Theoretical.Inverse.TraceNormalization.ProjectionOrder

/-! # One spectral step and the exact trace paid at its two endpoints -/

noncomputable section
namespace BoundaryDomains.RankRing

open Tracial Filter Topology
open scoped Classical ComplexOrder ComplexStarModule CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
variable {τ : R → ℂ} {A B P Q : R}

theorem strip_sandwich (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) (hp : IsStarProjection P) (he : A*P = A) :
    ∃ Q, IsStarProjection Q ∧ aboveCut A 0 * Q = aboveCut A 0 ∧
      Q ≤ softCut A 0 ∧ softCut A 0 ≤ P := by
  obtain ⟨Q,hq,hc,hk⟩ := F.positive_support hn (aboveCut_nonneg A 0)
  have hX : Q * softCut A 0 = Q := by
    have h := hk (softCut A 0 - 1) (by rw [mul_sub,aboveCut_fixed,mul_one,sub_self])
    rwa [mul_sub,mul_one,sub_eq_zero] at h
  have hY : softCut A 0 * P = softCut A 0 := by
    rw [← cutInverse_right ha,mul_assoc,he]
  exact ⟨Q,hq,hc,contraction_over (softCut_nonneg ha 0) (softCut_le A 0) hq hX,
    contraction_under (softCut_nonneg ha 0) (softCut_le A 0) hp hY⟩

variable {σ : R →+ ℂ}

theorem additive_mono (hpos : ∀ a, 0 ≤ (σ (star a*a)).re) (h : A ≤ B) :
    (σ A).re ≤ (σ B).re := by
  have hn := sub_nonneg.mpr h
  have hs := hpos (CFC.sqrt (B-A))
  rwa [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,CFC.sqrt_mul_sqrt_self _ hn,
    map_sub,Complex.sub_re,sub_nonneg] at hs

theorem step_error (F : FiniteFactor τ) (hpos : ∀ a, 0 ≤ (σ (star a*a)).re)
    (hp : (σ P).re = (τ P).re) (hq : (σ Q).re = (τ Q).re) (hu : Q ≤ A) (hv : A ≤ P) :
    |(σ A).re - (τ A).re| ≤ (τ P).re - (τ Q).re := by
  have hl := additive_mono hpos hu
  have hh := additive_mono hpos hv
  rw [hq] at hl
  rw [hp] at hh
  rw [abs_le]
  constructor <;> linarith [F.trace_mono hu,F.trace_mono hv]

end BoundaryDomains.RankRing
