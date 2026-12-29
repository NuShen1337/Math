import Theoretical.Inverse.FactorComparison.IdealKernel

/-! # Any two nonzero projections in a factor have a nonzero corner -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {P Q V W X Y : R}

theorem FiniteFactor.corner_nonzero (F : FiniteFactor τ) (hp : IsStarProjection P)
    (hp0 : P ≠ 0) (hq0 : Q ≠ 0) : ∃ Y, Q*Y*P ≠ 0 := by
  by_contra! he
  obtain ⟨T,ht,hk,hm⟩ := F.kernel_max Q
  have hc := F.center T (central_of_invariant ht (F.kernel_invariant ht hk hm))
  have hh := hk 1
  rw [mul_one,hc,← Algebra.commutes,← Algebra.smul_def] at hh
  have hz : τ T = 0 := (smul_eq_zero.mp hh).resolve_right hq0
  have ht0 : T = 0 := hc.trans (by rw [hz,map_zero])
  exact hp0 (hm P hp he (by rw [ht0,zero_mul]))

theorem FiniteFactor.corner_part (F : FiniteFactor τ) (hp : IsStarProjection P)
    (hq : IsStarProjection Q) (hp0 : P ≠ 0) (hq0 : Q ≠ 0) :
    ∃ V, PartialMap V ∧ V ≠ 0 ∧ V*P = V ∧ Q*V = V := by
  obtain ⟨Y,hy⟩ := F.corner_nonzero hp hp0 hq0
  obtain ⟨Z,hv,hn,hp'⟩ := F.partial_piece hy (P := P) (by rw [mul_assoc,hp.isIdempotentElem.eq])
  exact ⟨_,hv,hn,hp',by rw [← mul_assoc,← mul_assoc,← mul_assoc,hq.isIdempotentElem.eq]⟩

end BoundaryDomains.Tracial
