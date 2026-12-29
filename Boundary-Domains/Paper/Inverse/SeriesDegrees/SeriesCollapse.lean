import Statement.Foundations.RealInput.BinaryDecision
import Paper.Inverse.SeriesDegrees.UniformGraphSoft
import Paper.Foundations.EffectiveCuts.CompletenessCriterion

/-! # Equivalence with each second-level completeness assertion -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

open FiniteTest

theorem series_collapse (hm : MNYCompression) (hr : RealInput.Ordinary) (hl : Run Zero L)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) (ht : Run Zero T)
    (hs : OneSeries U.G m ρ T L) :
    (Reads jump U.a ↔ CompletePiTwo Equality) ∧
    (Reads jump U.a ↔ CompletePiTwo Perfect) := by
  have he := series_soft hr hl hc ht hs Run.oracle
  obtain ⟨hg,hp⟩ := exact_criteria hm hr
  exact ⟨he.trans hg,he.trans hp⟩

end BoundaryDomains.Effective
