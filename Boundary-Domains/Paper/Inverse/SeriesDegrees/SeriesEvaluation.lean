import Statement.Foundations.RealInput.BinaryDecision
import Paper.Inverse.SeriesDegrees.UniformGraphSoft

/-! # The two universal evaluation degrees -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

open FiniteTest

theorem series_evaluation (hm : MIPHalting) (hr : RealInput.Ordinary) (hl : Run Zero L)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) (ht : Run Zero T)
    (hs : OneSeries U.G m ρ T L) :
    (∀ X, Reads X U.A ↔ Run X jump) ∧
    ∀ X, Measures X Graph.a ↔ Reads X U.A ∧ Reads X U.a := by
  have he : ∀ X, Reads X U.A ↔ Run X jump := fun _ => series_strict hm hr hl hc ht hs
  refine ⟨he,fun X => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact ⟨(he X).mpr (h.soft_jump hm),h.at_input U⟩
  · exact (series_soft hr hl hc ht hs ((he X).mp h.1)).mp h.2

end BoundaryDomains.Effective
