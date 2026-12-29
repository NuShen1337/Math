import Theoretical.Inverse.TraceRange.TraceSplitting
import Theoretical.Inverse.TraceRange.TraceInterval

/-! # The intrinsic trace condition agrees with absence of minimal projections -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ} {P Q V W : R}

variable [Algebra ℂ R]

theorem FiniteFactor.no_minimal (F : FiniteFactor τ) (P : R)
    (hp : IsStarProjection P) (hn : P ≠ 0) :
    ∃ Q, IsStarProjection Q ∧ Q*P = Q ∧ Q ≠ 0 ∧ Q ≠ P := by
  have hu : 0 < (τ P).re := by
    rw [← proj_square τ hp]
    exact (F.nonneg _).lt_of_ne (fun h => hn ((F.faithful _).mp h.symm))
  obtain ⟨Q,hq,hb,ht,hl⟩ := F.small_corner hp.one_sub (x := 1) (by
    have he : τ 1 = 1 := by simpa using F.normalized 1
    rw [F.trace_sub,he,Complex.sub_re,Complex.one_re]
    linarith) le_rfl
  rw [sub_mul,one_mul,sub_eq_zero] at hb
  refine ⟨Q,hq,?_,?_,?_⟩
  · simpa only [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq]
      using congrArg star hb.symm
  · rintro rfl
    have hz : τ 0 = 0 := by simpa using F.normalized 0
    simp [hz] at ht
  · rintro rfl
    have he : τ 1 = 1 := by simpa using F.normalized 1
    rw [F.trace_sub,he,Complex.sub_re,Complex.one_re] at hl
    linarith

theorem FiniteFactor.of_no_minimal
    (hs : ∀ z : ℂ, star (algebraMap ℂ R z) = algebraMap ℂ R (star z))
    (hu : ∀ z : ℂ, τ (algebraMap ℂ R z) = z)
    (ha : ∀ X Y, τ (X+Y) = τ X + τ Y) (hl : ∀ (z : ℂ) X, τ (z • X) = z * τ X)
    (hadj : ∀ X, τ (star X) = star (τ X)) (hc : ∀ X Y, τ (X*Y) = τ (Y*X))
    (hp : ∀ X, 0 ≤ squareTwo τ X) (hf : ∀ X, squareTwo τ X = 0 ↔ X = 0)
    (hb : ∀ X, ∃ C : ℝ, ∀ Y, squareTwo τ (X*Y) ≤ C * squareTwo τ Y)
    (hcomp : TwoComplete τ)
    (hz : ∀ X, (∀ Y, X*Y = Y*X) → X = algebraMap ℂ R (τ X))
    (hd : ∀ P : R, IsStarProjection P → P ≠ 0 →
      ∃ Q, IsStarProjection Q ∧ Q*P = Q ∧ Q ≠ 0 ∧ Q ≠ P) :
    FiniteFactor τ := by
  refine ⟨hs,hu,ha,hl,hadj,hc,hp,hf,hb,hcomp,hz,small_from_splitting ?_ ha ?_ hd⟩
  · have he : τ 1 = 1 := by simpa using hu 1
    rw [he,Complex.one_re]
  · intro P h hn
    rw [← proj_square τ h]
    exact (hp _).lt_of_ne (fun ht => hn ((hf _).mp ht.symm))

end BoundaryDomains.Tracial
