import Theoretical.Bounds.ShiftChains.TerminalCounts
import Paper.Bounds.AffineReadings.AffineSupport

/-! # An affine feasible trajectory with an explicit bound on the number of shifts -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Classical

variable {K : Type} [RCLike K] {d q : ℕ} {A B : selfAdjoint (Block K d d)}

theorem real_descent (f : selfAdjoint (Block ℝ d d) →ᵃ[ℝ] (Fin q → ℝ))
    (A : selfAdjoint (Block ℝ d d)) (ha : A.val.PosSemidef) :
    ∃ (k : ℕ) (P : ℕ → selfAdjoint (Block ℝ d d)),
      P 0 = A ∧ (∀ i, (P i).val.PosSemidef ∧ f (P i) = f A) ∧
      (∀ i < k, supportStep (P i) (P (i+1))) ∧ (∀ i ≥ k, P i = P k) ∧
      k + (P k).val.rank ≤ A.val.rank ∧
      (P k).val.rank * ((P k).val.rank+1) ≤ 2*q := by
  obtain ⟨L,hL⟩ := extend_affine f
  obtain ⟨k,P,h₀,hf,hs,hc,ht⟩ := terminal_chain L ha
  refine ⟨k,P,h₀,fun i => ⟨(hf i).1,?_⟩,hs,hc,?_,terminal_real L (hf k).1 ht⟩
  · rw [hL (P i),hL A,(hf i).2]
  · exact (chain_length P k hs).trans_eq (congrArg (fun B => B.val.rank) h₀)

theorem complex_descent (f : selfAdjoint (Square d) →ᵃ[ℝ] (Fin q → ℝ))
    (A : selfAdjoint (Square d)) (ha : A.val.PosSemidef) :
    ∃ (k : ℕ) (P : ℕ → selfAdjoint (Square d)),
      P 0 = A ∧ (∀ i, (P i).val.PosSemidef ∧ f (P i) = f A) ∧
      (∀ i < k, supportStep (P i) (P (i+1))) ∧ (∀ i ≥ k, P i = P k) ∧
      k + (P k).val.rank ≤ A.val.rank ∧ (P k).val.rank ^ 2 ≤ q := by
  obtain ⟨L,hL⟩ := extend_affine f
  obtain ⟨k,P,h₀,hf,hs,hc,ht⟩ := terminal_chain L ha
  refine ⟨k,P,h₀,fun i => ⟨(hf i).1,?_⟩,hs,hc,?_,terminal_complex L (hf k).1 ht⟩
  · rw [hL (P i),hL A,(hf i).2]
  · exact (chain_length P k hs).trans_eq (congrArg (fun B => B.val.rank) h₀)

end BoundaryDomains.Bounds.Reduction
