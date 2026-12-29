import Statement.Inverse.FiniteTrace.FactorDataII
import Mathlib.Algebra.Star.StarProjection

/-! # Small projections from a concrete construction of all traces -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ} {P Q V W : R}

theorem small_from_range (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    ∃ P, star P = P ∧ P*P = P ∧ τ P = x) (ε : ℝ) (hε : 0 < ε) :
    ∃ P, IsStarProjection P ∧ 0 < (τ P).re ∧ (τ P).re < ε := by
  obtain ⟨P,ha,hp,ht⟩ := h (min 1 (ε/2)) (by positivity) (min_le_left _ _)
  refine ⟨P,⟨hp,ha⟩,?_⟩
  rw [ht,Complex.ofReal_re]
  exact ⟨by positivity,(min_le_right _ _).trans_lt (by linarith)⟩

end BoundaryDomains.Tracial
