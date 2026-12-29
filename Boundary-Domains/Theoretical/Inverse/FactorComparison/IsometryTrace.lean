import Theoretical.Inverse.FactorComparison.IsometryExtensions
import Theoretical.Inverse.TraceConvergence.ProjectionTrace

/-! # Tracial lengths of partial isometries and increments -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {P Q V W X Y : R}

theorem FiniteFactor.vanish (F : FiniteFactor τ) (h : star X * X = 0) : X = 0 := by
  have h0 := F.normalized 0
  rw [map_zero] at h0
  exact (F.faithful X).mp (by rw [squareTwo,h,h0,Complex.zero_re])

theorem FiniteFactor.gram_kernel (F : FiniteFactor τ) (h : star X * X * Y = 0) :
    X*Y = 0 := by
  apply F.vanish
  rw [star_mul,mul_assoc,← mul_assoc (star X),h,mul_zero]

theorem FiniteFactor.partial_of_source (F : FiniteFactor τ) (h : IsStarProjection (star V*V)) :
    PartialMap V := by
  have hs := F.gram_kernel (X := V) (Y := star V*V-1) (by
    rw [mul_sub,h.isIdempotentElem.eq,mul_one,sub_self])
  rwa [mul_sub,mul_one,← mul_assoc,sub_eq_zero] at hs

theorem FiniteFactor.partial_ball (F : FiniteFactor τ) (hv : PartialMap V) :
    InBall τ V := by
  intro Y
  have h := F.proj_ball hv.source_proj Y
  have he : star ((star V*V)*Y) * ((star V*V)*Y) = star (V*Y)*(V*Y) := by
    rw [star_mul,hv.source_proj.isSelfAdjoint.star_eq,mul_assoc,← mul_assoc (star V*V),
      hv.source_proj.isIdempotentElem.eq,star_mul,mul_assoc,mul_assoc]
  simpa only [squareTwo,he] using h

theorem FiniteFactor.partial_upper (F : FiniteFactor τ) (hv : PartialMap V) :
    squareTwo τ V ≤ 1 := F.proj_trace_le hv.source_proj

theorem AgreesOnPart.increase (h : AgreesOnPart V W) (F : FiniteFactor τ) :
    squareTwo τ (W-V) = squareTwo τ W - squareTwo τ V := by
  rw [F.qsub,pairing,h.1,squareTwo,squareTwo]
  ring

theorem AgreesOnPart.mono (h : AgreesOnPart V W) (F : FiniteFactor τ) :
    squareTwo τ V ≤ squareTwo τ W := by
  exact sub_nonneg.mp ((F.nonneg _).trans_eq (h.increase F))

theorem AgreesOnPart.eq (h : AgreesOnPart V W) (F : FiniteFactor τ)
    (hle : squareTwo τ W ≤ squareTwo τ V) : W = V := by
  apply sub_eq_zero.mp
  rw [← F.faithful,h.increase F,sub_eq_zero]
  exact le_antisymm hle (h.mono F)

end BoundaryDomains.Tracial
