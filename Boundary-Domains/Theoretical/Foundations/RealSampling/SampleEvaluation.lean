import Theoretical.Foundations.RealSampling.AllRealSamples

/-! # One algebraic assignment preserves the original zero exactly -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

variable {A B : SamplePair} {S : Subring SamplePair} {x : ℝ}

theorem sampled_assignment (h : Maximal FaithfulSamples S) (x : Assignment) :
    ∃ f : Key → ℕ → SampleReal, ∀ i, pairedReal (f i) (x i) ∈ S := by
  choose A ha he using fun i => all_samples h (x i)
  choose f hf _ using fun i => (h.1 (A i) (ha i)).1
  refine ⟨f,fun i => ?_⟩
  have hA : pairedReal (f i) (x i) = A i := Prod.ext (he i).symm (hf i)
  rw [hA]
  exact ha i

theorem Term.sample_value (p : Term) (hc : sampleConstant.range ≤ S)
    {x : Assignment} {f : Key → ℕ → SampleReal}
    (hf : ∀ i, pairedReal (f i) (x i) ∈ S) :
    ∃ g : ℕ → SampleReal, pairedReal g (p.evaluate x) ∈ S ∧
      ∀ n, p.evaluate (fun i => f i n) = (g n : ℝ) := by
  induction p with
  | coord i => exact ⟨f i,hf i,fun _ => rfl⟩
  | const q =>
    refine ⟨fun _ => q,hc ⟨q,?_⟩,fun n => ?_⟩
    · exact Prod.ext (by simp [sampleConstant,pairedReal,evaluate]) rfl
    simp [evaluate]
  | plus p q hp hq =>
    obtain ⟨a,ha,hpa⟩ := hp
    obtain ⟨b,hb,hqb⟩ := hq
    exact ⟨a+b,S.add_mem ha hb,fun n => by simp [evaluate,hpa,hqb]⟩
  | times p q hp hq =>
    obtain ⟨a,ha,hpa⟩ := hp
    obtain ⟨b,hb,hqb⟩ := hq
    exact ⟨a*b,S.mul_mem ha hb,fun n => by simp [evaluate,hpa,hqb]⟩

theorem algebraic_sample (p : Term) (h : ZeroExists p) :
    ∃ x : Assignment, (∀ i, IsAlgebraic ℚ (x i)) ∧ p.evaluate x = 0 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨S,hc,hs⟩ := maximal_samples
  obtain ⟨f,hf⟩ := sampled_assignment hs x
  obtain ⟨g,hg,he⟩ := p.sample_value hc hf
  have hz : (g : SampleGerm) = 0 := congrArg Prod.snd ((hs.1 _ hg).2 hx)
  rw [← Germ.coe_zero,Germ.coe_eq] at hz
  obtain ⟨n,hn⟩ := hz.exists
  refine ⟨fun i => f i n,fun i => mem_algebraicClosure_iff.mp (f i n).property,?_⟩
  exact (he n).trans (congrArg (fun u : SampleReal => (u : ℝ)) hn)

theorem realSampling : RealSampling := algebraic_sample

end BoundaryDomains.FiniteTest
