import Theoretical.Foundations.RealSampling.SampleLimits

/-! # A maximal subring on which real zeros hold eventually -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

variable {A B : SamplePair} {S : Subring SamplePair} {x : ℝ}

theorem sample_constants : FaithfulSamples sampleConstant.range := by
  rintro _ ⟨a,rfl⟩
  refine ⟨Approximates.constant a,fun ha => ?_⟩
  have he : a = 0 := Subtype.ext ha
  rw [he,map_zero]

theorem maximal_samples : ∃ S, sampleConstant.range ≤ S ∧ Maximal FaithfulSamples S := by
  apply zorn_le_nonempty₀ {T | FaithfulSamples T} _ _ sample_constants
  intro c hc h y hy
  have : Nonempty c := ⟨⟨y,hy⟩⟩
  let g : c → Subring SamplePair := fun i => i.val
  have hd : Directed (· ≤ ·) g := by
    intro i j
    rcases h.total i.property j.property with hij|hji
    · exact ⟨j,hij,le_rfl⟩
    exact ⟨i,le_rfl,hji⟩
  refine ⟨⨆ i, g i,?_,fun z hz => le_iSup g (⟨z,hz⟩ : c)⟩
  intro A hA
  obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed hd).mp hA
  exact hc i.property A hi

end BoundaryDomains.FiniteTest
