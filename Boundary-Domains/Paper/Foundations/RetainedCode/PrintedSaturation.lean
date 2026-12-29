import Theoretical.Foundations.TaggedGames.CompressionInput
import Theoretical.Foundations.RetainedCode.CompletePrint
import Theoretical.Foundations.RetainedCode.SmallFallback
import Theoretical.Foundations.GameCoding.TailCompletion
import Theoretical.Foundations.GameCoding.LabelOutputs
import Paper.Foundations.Retained.TrimCases
import Statement.Foundations.GameCoding.LiteratureGames
import Paper.Foundations.Packing.Commuting

/-! # The exact retained-vertex saturation map, with labels and no finite hit -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem Graph.fallback_scores (F : Coeff) :
    strict F (Graph.clique 2).G.Adj = 1 ∧ soft F (Graph.clique 2).G.Adj = 1 := by
  let X : SimpleGraph (Fin 2) := (Graph.clique 2).G
  have hs : X.IsIndepSet ↑({0} : Finset (Fin 2)) := by
    intro x hx y hy hn
    have hx' : x = 0 := mem_singleton.mp hx
    have hy' : y = 0 := mem_singleton.mp hy
    exact (hn (hx'.trans hy'.symm)).elim
  obtain ⟨P,hp,_,he⟩ := scalar_independent (G := X) (E := X.Adj)
    (fun _ _ h => h) one_pos F hs
  have h : 1 ≤ strict F X.Adj := by
    have hw := hp.le_envelope one_pos
    simpa only [strict,he,card_singleton,Nat.cast_one] using hw
  have hl := strict_le_soft F X.Adj
  have hu := Graph.fallback_cap F
  exact ⟨le_antisymm (hl.trans hu) h,le_antisymm hu (h.trans hl)⟩

theorem PrintedGames.retained (h : PrintedGames H) (p : ℕ → Prop)
    (hy : ∀ e, p e → tailStep (H.arena e))
    (hn : ∀ e, ¬p e → ∃ ε, 0 < ε ∧ (H.arena e).sound ε)
    (hno : ∀ e d, 0 < d → ∀ M : Strategy (H.questions e) (H.answers e) d,
      Measurement M → 0 < (H.arena e).loss M) :
    Uniform H.listed ∧ Run Zero H.listedLabel ∧ Numbering H.listed H.listedLabel ∧
      ∀ e, Saturated (H.listed.table e).G (H.listed.m e) (p e) ∧
        ∀ d, 0 < d → optimum .complex (H.listed.table e).G.Adj d 0 < H.listed.m e := by
  refine ⟨h.listed_uniform,h.listed_label,H.listed_numbering,fun e => ?_⟩
  by_cases hs : H.survive e
  · obtain ⟨v,hv,_⟩ := H.kept_numbering e
    have ht : H.listed.table e = H.keptGraph e := ite_eq_left hs
    have hm : H.listed.m e = H.questions e := ite_eq_left hs
    rw [ht,hm,hv]
    refine ⟨transfer_saturation (e := e) (q := p) v
      ((H.arena e).trimmed_saturation p e ((H.survive_iff e).mp hs)
        (fun hp => (hy e hp).approaches) (hn e)),?_⟩
    intro d hd
    rw [label_optimum]
    exact (H.arena e).trimmed_unattained (hno e) hd
  · have ht : H.listed.table e = Graph.clique 2 := ite_eq_right hs
    have hm : H.listed.m e = 2 := ite_eq_right hs
    rw [ht,hm]
    have hf : ¬p e := fun hp => hs ((H.survive_iff e).mpr
      (Arena.nonempty_of_approach (hy e hp).approaches))
    have hc : soft .complex (Graph.clique 2).G.Adj < ((2 : ℕ) : ℝ) :=
      (Graph.fallback_scores _).2.trans_lt (by norm_num)
    have hh := strict_le_soft .complex (Graph.clique 2).G.Adj
    refine ⟨⟨Graph.fallback_partition,hh,hc.le,fun h => (hf h).elim,fun _ => hc⟩,?_⟩
    intro d hd
    exact (Clip.optimum_le_envelope _ _ hd le_rfl).trans_lt (hh.trans_lt hc)

theorem MNYCompression.retained_checkers (h : MNYCompression) (p : ℕ → Prop) (hp : PiTwo p) :
    ∃ H : Games, PrintedGames H ∧ Uniform H.listed ∧ Run Zero H.listedLabel ∧
      Numbering H.listed H.listedLabel ∧
      ∀ e, Saturated (H.listed.table e).G (H.listed.m e) (p e) ∧
        ∀ d, 0 < d → optimum .complex (H.listed.table e).G.Adj d 0 < H.listed.m e := by
  obtain ⟨r,hr,hp⟩ := hp
  obtain ⟨H,hH,he⟩ := h.games r hr
  refine ⟨H,hH,hH.retained p (fun e hy => (he e).1 ((hp e).mp hy)) ?_
    (fun e => (he e).2.2)⟩
  intro e hn
  have hf := mt (hp e).mpr hn
  push Not at hf
  exact (he e).2.1 hf

end BoundaryDomains.Effective
