import Theoretical.Inverse.FactorComparison.OrthogonalPieces

/-! # Initial and final complements inside a prescribed corner -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {P Q V W X Y : R}

theorem smaller_projection (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : Q*P = Q) : P*Q = Q := by
  simpa only [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq] using congrArg star h

theorem residual_projection (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : Q*P = Q) : IsStarProjection (P-Q) ∧ (P-Q)*P = P-Q ∧ (P-Q)*(1-Q) = P-Q := by
  have g := smaller_projection hp hq h
  simp [isStarProjection_iff',star_sub,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq,
    sub_mul,mul_sub,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq,h,g]

theorem residual_range (hq : IsStarProjection Q) (hv : PartialMap V) (h : Q*V = V) :
    IsStarProjection (Q-V*star V) ∧ Q*(Q-V*star V) = Q-V*star V ∧
    (1-V*star V)*(Q-V*star V) = Q-V*star V := by
  have he : Q*(V*star V) = V*star V := by rw [← mul_assoc,h]
  obtain ⟨hs,h1,h2⟩ := residual_projection hq hv.range_proj
    (by simpa only [star_mul,star_star,hq.isSelfAdjoint.star_eq] using congrArg star he)
  exact ⟨hs,smaller_projection hq hs h1,smaller_projection hv.range_proj.one_sub hs h2⟩

theorem PartialMap.add_corner (hv : PartialMap V) (hs : V*P = V) (hr : Q*V = V)
    (hw : PartialMap W) (h1 : W*(P-star V*V) = W) (h2 : (Q-V*star V)*W = W)
    (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    PartialMap (V+W) ∧ (V+W)*P = V+W ∧ Q*(V+W) = V+W ∧ AgreesOnPart V (V+W) := by
  obtain ⟨_,hs',hs''⟩ := residual_projection hp hv.source_proj (by rw [mul_assoc,hs])
  obtain ⟨_,hr',hr''⟩ := residual_range hq hv hr
  have ha : W*P = W := by rw [← h1,mul_assoc,hs']
  have hb : Q*W = W := by rw [← h2,← mul_assoc,hr']
  obtain ⟨h,he⟩ := hv.join hw (hv.left_orthogonal (by rw [← h2,← mul_assoc,hr'']))
    (hv.right_orthogonal (by rw [← h1,mul_assoc,hs'']))
  exact ⟨h,by rw [add_mul,hs,ha],by rw [mul_add,hr,hb],he⟩

end BoundaryDomains.Tracial
