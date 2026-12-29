import Theoretical.Inverse.FactorComparison.IsometryExtensions

/-! # Orthogonal sums of projections and partial isometries -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {P Q V W X Y : R}

theorem projection_join (hp : IsStarProjection P) (hq : IsStarProjection Q) (h : P*Q = 0) :
    IsStarProjection (P+Q) ∧ AgreesOnPart P (P+Q) := by
  have g : Q*P = 0 := by
    simpa only [star_mul,star_zero,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq] using
      congrArg star h
  simp [isStarProjection_iff',AgreesOnPart,star_add,hp.isSelfAdjoint.star_eq,
    hq.isSelfAdjoint.star_eq,add_mul,mul_add,h,g,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq]

theorem PartialMap.join (hv : PartialMap V) (hw : PartialMap W) (h : star V*W = 0)
    (g : V*star W = 0) : PartialMap (V+W) ∧ AgreesOnPart V (V+W) := by
  have h' : star W*V = 0 := by simpa only [star_mul,star_star,star_zero] using congrArg star h
  have g' : W*star V = 0 := by simpa only [star_mul,star_star,star_zero] using congrArg star g
  refine ⟨?_,AgreesOnPart.add _ _ h' g'⟩
  rw [PartialMap,star_add,add_mul V W,mul_add V (star V),mul_add W (star V),g,g',add_zero,zero_add,
    add_mul,mul_add,mul_add,show V*star V*V = V from hv,show W*star W*W = W from hw,
    mul_assoc V,mul_assoc W,h,h',mul_zero,mul_zero,zero_add,add_zero]

theorem PartialMap.left_orthogonal (hv : PartialMap V)
    (h : (1 - V*star V)*W = W) : star V*W = 0 := by
  have hh : star V*V*star V = star V := by simpa only [PartialMap,star_star] using hv.adjoint
  rw [← h,← mul_assoc,mul_sub,mul_one,← mul_assoc,hh,sub_self,zero_mul]

theorem PartialMap.right_orthogonal (hv : PartialMap V)
    (h : W*(1 - star V*V) = W) : V*star W = 0 := by
  have h' := congrArg star h
  simp only [star_mul,star_sub,star_one,star_star] at h'
  simpa only [star_star] using hv.adjoint.left_orthogonal
    (W := star W) (by simpa only [star_star] using h')

end BoundaryDomains.Tracial
