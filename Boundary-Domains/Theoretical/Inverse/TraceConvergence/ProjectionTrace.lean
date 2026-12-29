import Theoretical.Inverse.TraceConvergence.TraceProducts
import Mathlib.Algebra.Star.StarProjection

/-! # Projections are contractions and bound the trace of a compression -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {P Q V W X Y : R}

theorem FiniteFactor.proj_ball (F : FiniteFactor τ) (hp : IsStarProjection P) :
    InBall τ P := by
  rw [F.ball_iff]
  intro Y
  have he : lengthTwo τ (P*Y)^2 = pairing τ Y (P*Y) := by
    rw [F.length_sq,squareTwo,pairing,star_mul,hp.isSelfAdjoint.star_eq,mul_assoc,
      ← mul_assoc P,hp.isIdempotentElem.eq]
  have h := he.trans_le (F.pair_bound Y (P*Y))
  nlinarith [nonneg_length τ Y]

omit [Algebra ℂ R] in
theorem proj_square (τ : R → ℂ) (hp : IsStarProjection P) :
    squareTwo τ P = (τ P).re := by
  rw [squareTwo,hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]

theorem FiniteFactor.compressed_trace (F : FiniteFactor τ) (hp : IsStarProjection P)
    (hx : InBall τ X) : (τ (X*P)).re ≤ (τ P).re := by
  calc
    _ = pairing τ P (X*P) := by
      rw [pairing,hp.isSelfAdjoint.star_eq,F.cyclic P,mul_assoc,hp.isIdempotentElem.eq]
    _ ≤ _ := F.pair_bound _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.left_ball hx _) (nonneg_length _ _)
    _ = _ := by rw [← sq,F.length_sq,proj_square τ hp]

theorem FiniteFactor.proj_trace_le (F : FiniteFactor τ) (hp : IsStarProjection P) :
    (τ P).re ≤ 1 := by
  have h := F.proj_ball hp 1
  rwa [mul_one,proj_square τ hp,← F.length_sq,F.length_one,one_pow] at h

end BoundaryDomains.Tracial
