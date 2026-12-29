import Statement.Foundations.RealInput.BinaryDecision
import Paper.Foundations.AttainedScope.SizedReduction
import Paper.Foundations.Attained.AttainedLanguage

/-! # The attained language and five-cycle family with arbitrary integer thresholds -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {T : Graph} {m n i j p r b d : ℕ}

theorem integer_cycle_family (cycle : CycleUndecidable) :
    ∃ f : Graph → Board × ℕ, Run Zero f ∧
      (∀ X, let T := gameGraph X fiveCycle
        let c := 2^((3*(X.n*fiveCycle.n)+2)^2)
        ∃ p r b, p < c ∧ r < c ∧ b < c ∧ Pattern T p r b ∧
          f X = (compiled T p r b (2*X.n),0)) ∧
      ¬Computes Zero (fun X => integerAttained (f X)) := by
  obtain ⟨f,hf,hs,_,he⟩ := short_hom fiveCycle
  exact ⟨f,hf,hs,fun h => cycle (h.ext fun X => (he X).symm)⟩

theorem integer_language (dec : RealInput.Ordinary)
    (odd : OddHardness) (cycle : CycleUndecidable) :
    Lists Zero integerAttained ∧
      (∀ p : ℕ → Prop, Lists Zero p → ManyOne p integerAttained) ∧
      ¬Computes Zero integerAttained ∧
      ¬∃ f : Board × ℕ → ℕ, Run Zero f ∧
        ∀ a, integerAttained a → ∃ d ≤ f a, integerReaches a d := by
  obtain ⟨f,hf,_,hn⟩ := integer_cycle_family cycle
  refine ⟨((enumerable dec).comp truncate_run).ext truncate_language,?_,
    fun h => hn (h.comp hf),?_⟩
  · intro p hp
    obtain ⟨g,hg,he⟩ := odd p hp
    obtain ⟨F,hF,_,_,hr⟩ := short_hom oddThree
    exact ⟨_,hF.comp hg,fun i => (he i).trans (hr _)⟩
  · rintro ⟨b,hb,he⟩
    apply (attained_language dec odd cycle).2.2.2
    refine ⟨_,hb.comp (Run.id.pair (Run.const 0)),fun a ha => ?_⟩
    obtain ⟨d,hd,hw⟩ := he (a,0) ((natural_language a).mpr ha)
    exact ⟨d,hd,(natural_order a d).mp hw⟩

end BoundaryDomains.Attained
