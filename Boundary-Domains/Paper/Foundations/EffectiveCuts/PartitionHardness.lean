import Paper.Foundations.EffectiveCuts.SaturationManyOne
import Paper.Foundations.EffectiveCuts.ReverseMachine

/-! # The supplied partition and the reversed signal -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem saturation_hardness (h : MNYCompression) : HardPiTwo Saturates := by
  intro p hp
  obtain ⟨F,hu,hs⟩ := h.scores p hp
  exact ⟨_,hu.graph.pair hu.count,fun e =>
    ⟨fun he => ⟨(hs e).1,(hs e).2.2.2.mp he⟩,fun he => (hs e).2.2.2.mpr he.2⟩⟩

theorem partition_hardness (h : MNYCompression) : HardPiTwo FullPartition := by
  intro p hp
  obtain ⟨F,hu,hs⟩ := h.scores p hp
  obtain ⟨c,hc,hc'⟩ := supply_colouring hu.graph hu.count (fun e => (hs e).1)
  exact ⟨_,hu.graph.pair (hu.count.pair hc),fun e =>
    ⟨fun he => ⟨hc' e,(hs e).2.2.2.mp he⟩,fun he => (hs e).2.2.2.mpr he.2⟩⟩

theorem UnitGraph.reverse_program (U : UnitGraph) (h : MNYCompression)
    (p : ℕ → Prop) (hp : PiTwo p) :
    ∃ Y : ℕ → Graph, Run Zero Y ∧ ∀ e, (Y e).G.Connected ∧ (p e ↔ Equality (Y e)) := by
  obtain ⟨F,hu,hs⟩ := h.scores p hp
  refine ⟨_,hu.graph.reverse hu.count U,fun e => ?_⟩
  exact ⟨(U.reversed _ _ (hs e).2.1).1,
    (hs e).2.2.1.trans (U.equality_signal _ _ (hs e).2.1).symm⟩

end BoundaryDomains.Effective
