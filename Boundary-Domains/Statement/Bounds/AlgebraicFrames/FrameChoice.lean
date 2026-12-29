import Statement.Foundations.RealSampling.SamplePairs

/-! # A fixed choice of algebraic representatives for real entries -/

noncomputable section
namespace BoundaryDomains.Bounds.AlgFrame

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest

def ringOfPairs : Subring SamplePair :=
  Classical.epsilon fun S : Subring SamplePair => sampleConstant.range ≤ S ∧ Maximal FaithfulSamples S

def seq (x : ℝ) : ℕ → SampleReal :=
  Classical.epsilon fun u : ℕ → SampleReal => pairedReal u x ∈ ringOfPairs ∧
    Tendsto (fun i => (u i : ℝ)) atTop (𝓝 x)

def atIndex (n : ℕ) (x : ℝ) : ℝ := seq x n

end BoundaryDomains.Bounds.AlgFrame
