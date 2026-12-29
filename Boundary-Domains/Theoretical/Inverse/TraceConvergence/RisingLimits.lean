import Theoretical.Inverse.TraceConvergence.TraceProducts

/-! # An increasing real sequence controls Cauchy differences -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {X Y : ℕ → R} {A B : R}

theorem FiniteFactor.rising_cauchy (F : FiniteFactor τ) (f : ℕ → ℝ)
    (hb : ∀ i, f i ≤ 1)
    (hd : ∀ i j, i ≤ j → squareTwo τ (X j-X i) ≤ f j - f i) : TwoCauchy τ X := by
  have hm : Monotone f := fun i j h => sub_nonneg.mp ((F.nonneg _).trans (hd i j h))
  have ht := tendsto_atTop_ciSup hm (show BddAbove (Set.range f) from ⟨1,
    Set.forall_mem_range.mpr hb⟩)
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε he
  have hl (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (h : i ≤ j) :
      squareTwo τ (X j-X i) < ε := by
    have hd' := hN j hj i hi
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm h))] at hd'
    exact (hd i j h).trans_lt hd'
  refine ⟨N,fun i hi j hj => ?_⟩
  rcases le_total j i with h|h
  · exact hl _ _ hj hi h
  rw [← F.length_sq,F.length_diff,F.length_sq]
  exact hl _ _ hi hj h

end BoundaryDomains.Tracial
