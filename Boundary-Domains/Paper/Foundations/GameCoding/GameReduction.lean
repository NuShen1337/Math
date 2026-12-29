import Theoretical.Foundations.GameCoding.TailCompletion
import Theoretical.Foundations.GameCoding.UniformGames
import Theoretical.Foundations.GameCoding.LabelOutputs
import Paper.Foundations.Saturation.FormalSaturation

/-! # The uniform graph conversion from compressed games -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

variable {H : Games} {e i j a b : ℕ}

theorem PrintedGames.saturation (h : PrintedGames H) (p : ℕ → Prop)
    (hy : ∀ e, p e → tailStep (H.arena e))
    (hn : ∀ e, ¬p e → ∃ ε, 0 < ε ∧ (H.arena e).sound ε) :
    Uniform H.samples ∧ Run Zero H.clique ∧ Numbering H.samples H.clique ∧
      ∀ e, Saturated (H.samples.table e).G (H.samples.m e) (p e) := by
  refine ⟨h.uniform,h.cliques,H.numbering,fun e => ?_⟩
  exact transfer_saturation (e := e) (q := p) (number _ _)
    ((H.arena e).saturation p e (fun hp => (hy e hp).approaches) (hn e))

end BoundaryDomains.Effective
