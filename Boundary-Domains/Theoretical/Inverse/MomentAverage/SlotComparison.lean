import Theoretical.Inverse.TraceRange.TraceInterval
import Theoretical.Inverse.SpectralCuts.GramCuts
import Mathlib.Analysis.CStarAlgebra.Projection

/-! # Subprojections with a prescribed trace and matching partial isometries -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem FiniteFactor.trace_proj_eq (F : FiniteFactor τ)
    (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : P ≤ Q) (ht : (τ Q).re ≤ (τ P).re) : P = Q := by
  have hr := (hp.le_iff_sub hq).mp h
  have hv : (τ (Q-P)).re ≤ 0 := by rw [F.trace_sub,Complex.sub_re,sub_nonpos]; exact ht
  have hz := le_antisymm hv (F.trace_nonneg hr.nonneg)
  rw [← proj_square τ hr,F.faithful,sub_eq_zero] at hz
  exact hz.symm

theorem FiniteFactor.projection_below (F : FiniteFactor τ)
    (hq : IsStarProjection Q) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ (τ Q).re) :
    ∃ P, IsStarProjection P ∧ P ≤ Q ∧ (τ P).re = t := by
  obtain ⟨A,ha,hb,hc⟩ := F.traces t ht (hu.trans (F.proj_trace_le hq))
  have hp : IsStarProjection A := ⟨hb,ha⟩
  obtain ⟨V,hv,he⟩ := F.compare_projections hp hq (by rw [hc,Complex.ofReal_re]; exact hu)
  have hw := F.partial_of_source (V := V) (hv.symm ▸ hp)
  refine ⟨_,hw.range_proj,(hw.range_proj.le_iff_mul_eq_right hq).mpr ?_,?_⟩
  · rw [← mul_assoc,he]
  rw [F.cyclic,hv,hc,Complex.ofReal_re]

theorem FiniteFactor.projection_between (F : FiniteFactor τ)
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (h : P ≤ Q)
    {t : ℝ} (hl : (τ P).re ≤ t) (hu : t ≤ (τ Q).re) :
    ∃ X, IsStarProjection X ∧ P ≤ X ∧ X ≤ Q ∧ (τ X).re = t := by
  have hd := (hp.le_iff_sub hq).mp h
  obtain ⟨Y,hy,hb,ht⟩ := F.projection_below hd (sub_nonneg.mpr hl)
    (by rw [F.trace_sub,Complex.sub_re]; linarith)
  have he : P*Y = 0 := by
    have hs := (hy.le_iff_mul_eq_right hd).mp hb
    have hx : P*(Q-P) = 0 := by
      rw [mul_sub,(hp.le_iff_mul_eq_left hq).mp h,hp.isIdempotentElem.eq,sub_self]
    exact (congrArg (P*·) hs).symm.trans (by rw [← mul_assoc,hx,zero_mul])
  refine ⟨_,(projection_join hp hy he).1,le_add_of_nonneg_right hy.nonneg,?_,?_⟩
  · rw [add_comm]; exact le_sub_iff_add_le.mp hb
  rw [F.additive,Complex.add_re,ht]; ring

theorem FiniteFactor.equal_slots (F : FiniteFactor τ) (hp : IsStarProjection P)
    (hq : IsStarProjection Q) (ht : (τ P).re = (τ Q).re) :
    ∃ V, star V * V = P ∧ V * star V = Q ∧ V * P = V ∧ Q * V = V := by
  obtain ⟨V,hv,he⟩ := F.compare_projections hp hq ht.le
  have hw := F.partial_of_source (V := V) (hv.symm ▸ hp)
  refine ⟨V,hv,F.trace_proj_eq hw.range_proj hq ?_ ?_,?_,he⟩
  · exact (hw.range_proj.le_iff_mul_eq_right hq).mpr (by rw [← mul_assoc,he])
  · rw [F.cyclic,hv,ht]
  rw [← hv,← mul_assoc]; exact hw

end BoundaryDomains.Tracial
