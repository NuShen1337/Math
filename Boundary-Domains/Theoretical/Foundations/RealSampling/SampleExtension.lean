import Theoretical.Foundations.RealSampling.SampleInverses

/-! # Adjoining a pair that preserves all polynomial zeros -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

variable {A B : SamplePair} {S : Subring SamplePair} {x : ℝ}

theorem Approximates.pow (h : Approximates A) (n : ℕ) : Approximates (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Approximates.polynomial (h : Approximates A) (hs : FaithfulSamples S)
    (p : Polynomial S) : Approximates (eval₂ S.subtype A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add]
    exact hp.add hq
  | monomial n a =>
    rw [eval₂_monomial]
    exact ((hs a a.property).1).mul (h.pow n)

theorem extend_samples (h : Maximal FaithfulSamples S) (ha : Approximates A)
    (hr : ∀ p : Polynomial S, eval₂ (firstValue S) A.1 p = 0 →
      eval₂ (sequenceValue S) A.2 p = 0) : A ∈ S := by
  let φ := eval₂RingHom S.subtype A
  have hφ : FaithfulSamples φ.range := by
    rintro _ ⟨p,rfl⟩
    refine ⟨ha.polynomial h.1 p,fun hp => Prod.ext hp ?_⟩
    change RingHom.snd ℝ SampleGerm (eval₂ S.subtype A p) = 0
    change RingHom.fst ℝ SampleGerm (eval₂ S.subtype A p) = 0 at hp
    rw [hom_eval₂] at hp ⊢
    exact hr p hp
  have hs : S ≤ φ.range := by
    intro z hz
    exact ⟨C ⟨z,hz⟩,eval₂_C _ _⟩
  exact h.2 hφ hs (show A ∈ φ.range from ⟨X,eval₂_X _ _⟩)

end BoundaryDomains.FiniteTest
