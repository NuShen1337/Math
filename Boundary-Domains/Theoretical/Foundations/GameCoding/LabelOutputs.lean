import Statement.Foundations.Oracle.JumpData
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences
import Statement.Foundations.Saturation.ArenaGraph
import Statement.Foundations.Padded.PaddedModel

/-! # Transferring both endpoint alternatives through a vertex numbering -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

variable {D : SimpleGraph V} {e : ℕ} {q : ℕ → Prop}

theorem transfer_partition (f : V ≃ Fin n) (hp : HasPartition D m) :
    HasPartition (label D f).G m := by
  obtain ⟨c,hs,hc⟩ := hp
  refine ⟨c ∘ f.symm,hs.comp f.symm.surjective,?_⟩
  intro u v hne he
  exact hc _ _ (fun hx => hne (f.symm.injective hx)) he

variable [Fintype V]

theorem transfer_saturation (f : V ≃ Fin n) (hp : Saturated D m (q e)) :
    Saturated (label D f).G m (q e) := by
  rw [Saturated,label_strict,label_soft]
  exact ⟨transfer_partition f hp.1,hp.2⟩

theorem transfer_constant (f : V ≃ Fin n) (hp : Constant D m (Halt e)) :
    Constant (label D f).G m (Halt e) := by
  have hn : Fintype.card (Fin (label D f).n) = Fintype.card V := Fintype.card_congr f.symm
  refine ⟨hp.cap_pos,hn.symm ▸ hp.size_pos,?_,?_,?_⟩
  · intro z hz hw
    rw [hn] at hw
    rw [label_envelope]
    exact hp.upper z hz hw
  · intro hh
    obtain ⟨d,hd,hr⟩ := hp.yes hh
    exact ⟨d,hd,(label_optimum _ _ _ _ _).trans hr⟩
  · intro hh z hz hw
    rw [hn] at hw
    rw [label_envelope]
    exact hp.no hh z hz hw

end BoundaryDomains.Effective
