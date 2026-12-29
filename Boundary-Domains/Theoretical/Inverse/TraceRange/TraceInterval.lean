import Theoretical.Inverse.TraceRange.ClosedCeiling

/-! # Filling an arbitrary real trace by comparison with a complementary corner -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ} {P Q V W : R}

variable [Algebra ℂ R]

theorem FiniteFactor.small_corner (F : FiniteFactor τ)
    (hp : IsStarProjection P) {x : ℝ} (h : (τ P).re < x) (hx : x ≤ 1) :
    ∃ Q, IsStarProjection Q ∧ P*Q = 0 ∧ 0 < (τ Q).re ∧ (τ Q).re < x - (τ P).re := by
  obtain ⟨A,ha,ha',hb⟩ := F.small _ (sub_pos.mpr h)
  have h1 : τ 1 = 1 := by simpa using F.normalized 1
  have hk : (τ A).re ≤ (τ (1-P)).re := by
    rw [F.trace_sub,h1,Complex.sub_re,Complex.one_re]
    linarith
  obtain ⟨V,hv,he⟩ := F.compare_projections ha hp.one_sub hk
  have hw := F.partial_of_source (V := V) (hv.symm ▸ ha)
  refine ⟨_,hw.range_proj,?_,?_⟩
  · have h0 : P*V = 0 := by
      rw [sub_mul,one_mul] at he
      exact sub_eq_self.mp he
    rw [← mul_assoc,h0,zero_mul]
  rw [F.cyclic,hv]
  exact ⟨ha',hb⟩

theorem FiniteFactor.traces (F : FiniteFactor τ)
    (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ P, star P = P ∧ P*P = P ∧ τ P = x := by
  obtain ⟨P,hp,ht,hm⟩ := F.maximal_projection hx
  have he : (τ P).re = x := by
    by_contra! h
    obtain ⟨Q,hq,hpq,hq',hb⟩ := F.small_corner hp (ht.lt_of_ne h) hu
    obtain ⟨h1,h2⟩ := projection_join hp hq hpq
    have hw := hm (P+Q) h1 (by rw [F.additive,Complex.add_re]; linarith) h2
    have h0 := congrArg (fun A => (τ A).re) hw
    rw [F.additive,Complex.add_re] at h0
    linarith
  refine ⟨P,hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq,Complex.ext he ?_⟩
  have hi := F.adjoint P
  rw [hp.isSelfAdjoint.star_eq] at hi
  have hh := congrArg Complex.im hi
  rw [Complex.star_def,Complex.conj_im] at hh
  rw [Complex.ofReal_im]
  linarith

end BoundaryDomains.Tracial
