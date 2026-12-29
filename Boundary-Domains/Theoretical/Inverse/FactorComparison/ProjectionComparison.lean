import Theoretical.Inverse.FactorComparison.NonzeroCorner
import Theoretical.Inverse.FactorComparison.ProjectionRemainders

/-! # Trace comparison in a factor from its intrinsic tracial conditions -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {P Q V W X Y : R}

theorem FiniteFactor.maximal_corner (F : FiniteFactor τ) (P Q : R) :
    ∃ V, PartialMap V ∧ V*P = V ∧ Q*V = V ∧
      ∀ W, PartialMap W → W*P = W → Q*W = W → AgreesOnPart V W → W = V := by
  let M := {U : R | PartialMap U ∧ U*P = U ∧ Q*U = U}
  have hz : 0 ∈ M := ⟨.zero,zero_mul _,mul_zero _⟩
  have hc (Z : ℕ → R) (W : R) (hm : ∀ i, Z i ∈ M) (h : LimitTwo τ Z W) : W ∈ M :=
    ⟨h.partial_map F (fun i => (hm i).1),
      F.same_limit (h.mul_right F P) h (fun i => (hm i).2.1),
      F.same_limit (h.mul_left F Q) h (fun i => (hm i).2.2)⟩
  obtain ⟨V,⟨hv,hs,hr⟩,h⟩ := F.maximal_part M hz (fun _ k => k.1) hc
  exact ⟨V,hv,hs,hr,fun W hw hwp hqw => h W ⟨hw,hwp,hqw⟩⟩

theorem FiniteFactor.comparison_dichotomy (F : FiniteFactor τ) (hp : IsStarProjection P)
    (hq : IsStarProjection Q) : ∃ V, PartialMap V ∧ V*P = V ∧ Q*V = V ∧
      (star V*V = P ∨ V*star V = Q) := by
  obtain ⟨V,hv,hs,hr,hm⟩ := F.maximal_corner P Q
  refine ⟨V,hv,hs,hr,?_⟩
  by_contra! h
  obtain ⟨W,hw,hn,h1,h2⟩ := F.corner_part
    (residual_projection hp hv.source_proj (by rw [mul_assoc,hs])).1
    (residual_range hq hv hr).1 (sub_ne_zero.mpr h.1.symm) (sub_ne_zero.mpr h.2.symm)
  obtain ⟨hu,hp',hq',he⟩ := hv.add_corner hs hr hw h1 h2 hp hq
  exact hn (add_left_cancel ((hm (V+W) hu hp' hq' he).trans (add_zero V).symm))

theorem FiniteFactor.compare_projections (F : FiniteFactor τ) {P Q : R}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (ht : (τ P).re ≤ (τ Q).re) :
    ∃ V : R, star V * V = P ∧ Q * V = V := by
  obtain ⟨V,hv,hs,hr,h⟩ := F.comparison_dichotomy hp hq
  refine ⟨V,?_,hr⟩
  rcases h with h|h
  · exact h
  have he := (residual_projection hp hv.source_proj (by rw [mul_assoc,hs])).1
  have ht' : (τ (P-star V*V)).re ≤ 0 := by
    rw [F.trace_sub,Complex.sub_re,F.cyclic,h,sub_nonpos]
    exact ht
  have hz := le_antisymm ht' ((F.nonneg _).trans_eq (proj_square τ he))
  rw [← proj_square τ he,F.faithful,sub_eq_zero] at hz
  exact hz.symm

end BoundaryDomains.Tracial
