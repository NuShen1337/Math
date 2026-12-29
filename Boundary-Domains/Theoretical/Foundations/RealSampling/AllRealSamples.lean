import Theoretical.Foundations.RealSampling.LiftedPolynomial

/-! # Every real number occurs in the maximal ring of samples -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

variable {A B : SamplePair} {S : Subring SamplePair} {x : ℝ}

theorem minimal_regular {K : Type} [Field K] [CharZero K] [Algebra K ℝ]
    (h : IsIntegral K x) : aeval x (derivative (minpoly K x)) ≠ 0 := by
  intro hz
  have hd := (minpoly.natDegree_pos h).ne'
  have hl := natDegree_le_of_dvd (minpoly.dvd K x hz) (derivative_ne_zero.mpr hd)
  exact (natDegree_derivative_lt hd).not_ge hl

theorem rational_samples (x : ℝ) : ∃ A : SamplePair, A.1 = x ∧ Approximates A := by
  obtain ⟨f,_,_,hf⟩ := Real.exists_seq_rat_strictMono_tendsto x
  let g : ℕ → SampleReal := fun i => f i
  exact ⟨pairedReal g x,rfl,g,rfl,by simpa [g,pairedReal] using hf⟩

theorem all_samples (h : Maximal FaithfulSamples S) (x : ℝ) :
    ∃ A ∈ S, A.1 = x := by
  let field := sampleField h
  let embed := (firstValue S).toAlgebra
  let ch := (firstValue S).charZero
  have ht (p : Polynomial S) (y : ℝ) : eval₂ (firstValue S) y p = aeval y p := rfl
  by_cases hx : IsAlgebraic S x
  · have hi := hx.isIntegral
    obtain ⟨A,ha,hl,he⟩ := lift_regular_root (x := x) (p := minpoly S x) h.1
      (by rw [ht,minpoly.aeval]) (by rw [ht]; exact minimal_regular hi)
    refine ⟨A,extend_samples h hl ?_,ha⟩
    intro p hp
    rw [ha,ht] at hp
    exact eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (minpoly.dvd S x hp) he
  obtain ⟨A,ha,hl⟩ := rational_samples x
  refine ⟨A,extend_samples h hl ?_,ha⟩
  intro p hp
  have hz : p = 0 := by
    by_contra hn
    rw [ha,ht] at hp
    exact hx ⟨p,hn,hp⟩
  rw [hz,eval₂_zero]

end BoundaryDomains.FiniteTest
