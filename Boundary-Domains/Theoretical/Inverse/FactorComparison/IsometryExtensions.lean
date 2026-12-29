import Statement.Inverse.FactorComparison.IsometryParts

/-! # The extension relation preserves both initial and final parts -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {P Q V W X Y : R}

theorem projection_partial (hp : IsStarProjection P) : PartialMap P := by
  rw [PartialMap,hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq,hp.isIdempotentElem.eq]

theorem PartialMap.adjoint (h : PartialMap V) : PartialMap (star V) := by
  simpa only [PartialMap,star_mul,star_star,mul_assoc] using congrArg star (show V*star V*V = V from h)

theorem PartialMap.range_proj (h : PartialMap V) : IsStarProjection (V*star V) := by
  rw [isStarProjection_iff',← mul_assoc,show V*star V*V = V from h,star_mul,star_star]
  exact ⟨rfl,rfl⟩

theorem PartialMap.source_proj (h : PartialMap V) : IsStarProjection (star V*V) := by
  simpa only [star_star] using h.adjoint.range_proj

theorem PartialMap.on_source (h : PartialMap V) : V*(star V*V) = V := by
  rw [← mul_assoc]
  exact h

theorem PartialMap.zero : PartialMap (0 : R) := by
  simp [PartialMap]

theorem AgreesOnPart.self (V : R) : AgreesOnPart V V := ⟨rfl,rfl⟩

theorem AgreesOnPart.zero (V : R) : AgreesOnPart 0 V := by
  simp [AgreesOnPart]

theorem AgreesOnPart.adjoint (h : AgreesOnPart V W) : AgreesOnPart (star V) (star W) := by
  simpa only [AgreesOnPart,star_star] using And.intro h.2 h.1

theorem AgreesOnPart.on_source (h : AgreesOnPart V W) (hv : PartialMap V) :
    W*(star V*V) = V := by
  rw [← mul_assoc,h.2]
  exact hv

theorem AgreesOnPart.compose_source (h : AgreesOnPart V W) (g : AgreesOnPart W X)
    (hv : PartialMap V) : star X * V = star V * V := by
  calc
    _ = star X * (W * (star V * V)) := by rw [h.on_source hv]
    _ = star W * (W * (star V * V)) := by rw [← mul_assoc,g.1,mul_assoc]
    _ = _ := by rw [h.on_source hv,h.1]

theorem AgreesOnPart.trans (h : AgreesOnPart V W) (g : AgreesOnPart W X)
    (hv : PartialMap V) : AgreesOnPart V X := by
  refine ⟨h.compose_source g hv,?_⟩
  simpa only [star_star] using h.adjoint.compose_source g.adjoint hv.adjoint

theorem AgreesOnPart.add (V W : R) (h : star W * V = 0) (g : W * star V = 0) :
    AgreesOnPart V (V+W) := by
  simp [AgreesOnPart,star_add,add_mul,h,g]

end BoundaryDomains.Tracial
