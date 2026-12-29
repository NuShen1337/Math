import Theoretical.Foundations.RealSampling.SampleExtension
import Theoretical.Foundations.RealSampling.SampleRoots

/-! # Representatives of a polynomial over a subring of samples -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

variable {A B : SamplePair} {S : Subring SamplePair} {x : ℝ}

theorem polynomial_samples (hs : FaithfulSamples S) (p : Polynomial S) :
    ∃ P : ℕ → Polynomial SampleReal,
      (∀ y : ℝ, Tendsto (fun n => aeval y (P n)) atTop (𝓝 (eval₂ (firstValue S) y p))) ∧
      ∀ f : ℕ → SampleReal, ((fun n => (P n).eval (f n)) : SampleGerm) =
        eval₂ (sequenceValue S) (f : SampleGerm) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hp,hp'⟩ := hp
    obtain ⟨Q,hq,hq'⟩ := hq
    refine ⟨fun n => P n + Q n,fun y => ?_,fun f => ?_⟩
    · simp only [map_add,eval₂_add]
      exact (hp y).add (hq y)
    simp only [eval_add,eval₂_add,← hp' f,← hq' f]
    rfl
  | monomial k a =>
    obtain ⟨u,hu,ht⟩ := (hs _ a.property).1
    refine ⟨fun n => monomial k (u n),fun y => ?_,fun f => ?_⟩
    · simp only [aeval_monomial,eval₂_monomial]
      exact ht.mul (tendsto_const_nhds (x := y^k))
    change (u : SampleGerm) = sequenceValue S a at hu
    simp only [eval_monomial,eval₂_monomial,← hu]
    rfl

theorem lift_regular_root (hs : FaithfulSamples S) {p : Polynomial S}
    (hp : eval₂ (firstValue S) x p = 0)
    (hd : eval₂ (firstValue S) x p.derivative ≠ 0) :
    ∃ A : SamplePair, A.1 = x ∧ Approximates A ∧ eval₂ (sequenceValue S) A.2 p = 0 := by
  obtain ⟨P,ht,he⟩ := polynomial_samples hs p
  rw [eval₂_eq_eval_map] at hp hd
  rw [← derivative_map] at hd
  obtain ⟨f,hf,hr⟩ := sample_root_sequence (P := P) hp hd fun y => by
    rw [← eval₂_eq_eval_map]
    exact ht y
  refine ⟨pairedReal f x,rfl,⟨f,rfl,hf⟩,?_⟩
  change eval₂ (sequenceValue S) (f : SampleGerm) p = 0
  rw [← he f,← Germ.coe_zero,Germ.coe_eq]
  exact hr

end BoundaryDomains.FiniteTest
