import Statement.Bounds.AlgebraicFrames.FrameChoice
import Theoretical.Foundations.RealSampling.SampleEvaluation

/-! # Algebraic representatives that preserve finite systems of real identities -/

noncomputable section
namespace BoundaryDomains.Bounds.AlgFrame

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest

theorem property : sampleConstant.range ≤ ringOfPairs ∧
    Maximal FaithfulSamples ringOfPairs := Classical.epsilon_spec maximal_samples

theorem representatives (x : ℝ) :
    ∃ u : ℕ → SampleReal, pairedReal u x ∈ ringOfPairs ∧
      Tendsto (fun i => (u i : ℝ)) atTop (𝓝 x) := by
  obtain ⟨A,hA,hx⟩ := all_samples property.2 x
  obtain ⟨u,hu,ht⟩ := (property.2.1 A hA).1
  rw [← hx]
  refine ⟨u,?_,ht⟩
  rwa [show pairedReal u A.1 = A from Prod.ext rfl hu]

theorem seq_mem (x : ℝ) : pairedReal (seq x) x ∈ ringOfPairs :=
  (Classical.epsilon_spec (representatives x)).1

theorem converges (x : ℝ) : Tendsto (fun i => atIndex i x) atTop (𝓝 x) :=
  (Classical.epsilon_spec (representatives x)).2

theorem algebraic (n : ℕ) (x : ℝ) : IsAlgebraic ℚ (atIndex n x) :=
  mem_algebraicClosure_iff.mp (seq x n).property

theorem agrees {x : ℝ} {u : ℕ → SampleReal} (h : pairedReal u x ∈ ringOfPairs) :
    ∀ᶠ n in atTop, atIndex n x = u n := by
  have g := ringOfPairs.sub_mem (seq_mem x) h
  have he := sub_eq_zero.mp ((property.2.1 _ g).2 (sub_self x))
  have hn : (seq x : SampleGerm) = (u : SampleGerm) := congrArg Prod.snd he
  rw [Germ.coe_eq] at hn
  exact hn.mono fun _ e => congrArg (fun a : SampleReal => (a:ℝ)) e

theorem fixed {x : ℝ} (hx : IsAlgebraic ℚ x) : ∀ᶠ n in atTop, atIndex n x = x := by
  let c : SampleReal := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  exact agrees (u := fun _ => c) (x := x) (property.1 ⟨c,rfl⟩)

end BoundaryDomains.Bounds.AlgFrame
