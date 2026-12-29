import Theoretical.Inverse.SpectralCuts.SupportLimits

/-! # A positive contraction supported between two projections -/

noncomputable section
namespace BoundaryDomains.RankRing

open Tracial Filter Topology
open scoped Classical ComplexOrder ComplexStarModule CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
variable {τ : R → ℂ} {A B P Q : R}

theorem contraction_under (ha : 0 ≤ A) (hb : A ≤ 1) (hp : IsStarProjection P)
    (h : A*P = A) : A ≤ P := by
  have hr : P*A = A := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq,(IsSelfAdjoint.of_nonneg ha).star_eq]
      using congrArg star h
  have hl := star_left_conjugate_le_conjugate hb P
  rwa [hp.isSelfAdjoint.star_eq,hr,h,mul_one,hp.isIdempotentElem.eq] at hl

theorem contraction_over (ha : 0 ≤ A) (hb : A ≤ 1) (hp : IsStarProjection P)
    (h : P*A = P) : P ≤ A := by
  have hr : A*P = P := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq,(IsSelfAdjoint.of_nonneg ha).star_eq]
      using congrArg star h
  have hl := contraction_under (sub_nonneg.mpr hb) (sub_le_self _ ha) hp.one_sub
    (by rw [mul_sub,mul_one,sub_mul,one_mul,hr,sub_self,sub_zero])
  exact (sub_le_sub_iff_left 1).mp hl

theorem unit_spectral_split (ha : 0 ≤ A) :
    softCut A 0 + aboveCut A 0 = A := by
  have he (x : ℝ) : softAt 0 x + aboveAt 0 x = x := by
    rcases le_total (cutLevel 0) x with hx|hx
    · rw [softAt_eq_one hx,aboveAt,max_eq_left (sub_nonneg.mpr hx)]
      simp [cutLevel]
    rw [softAt,invAt,max_eq_left hx,aboveAt,max_eq_right (sub_nonpos.mpr hx)]
    simp [cutLevel]
  unfold softCut aboveCut
  rw [← cfc_add (a := A) _ _ (softAt_continuous 0).continuousOn (aboveAt_continuous 0).continuousOn]
  simp only [he,cfc_id' ℝ A (IsSelfAdjoint.of_nonneg ha)]

omit [PartialOrder R] [StarOrderedRing R] in
theorem above_unit_norm {n : ℕ} (h : ‖A‖ ≤ n+1) : ‖aboveCut A 0‖ ≤ n := by
  rcases subsingleton_or_nontrivial R with h₁|h₁
  · simp [Subsingleton.elim (aboveCut A 0) 0]
  apply norm_cfc_le (by positivity)
  intro x hx
  have hv : x ≤ (n:ℝ)+1 :=
    (le_abs_self _).trans ((spectrum.norm_le_norm_of_mem hx).trans h)
  rw [aboveAt,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),max_le_iff]
  exact ⟨by simp [cutLevel]; linarith,by positivity⟩

end BoundaryDomains.RankRing
