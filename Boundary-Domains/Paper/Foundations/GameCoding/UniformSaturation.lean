import Theoretical.Foundations.TaggedGames.CompressionInput
import Paper.Foundations.GameCoding.GameReduction
import Paper.Foundations.Saturation.Nonattainment

/-! # A computable saturation map with all labels supplied -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

theorem MNYCompression.labelled_unattained (h : MNYCompression) (p : ℕ → Prop) (hp : PiTwo p) :
    ∃ (F : Samples) (c : ℕ × ℕ → ℕ), Uniform F ∧ Run Zero c ∧ Numbering F c ∧
      (∀ e, Saturated (F.table e).G (F.m e) (p e)) ∧
      ∀ e d, 0 < d → optimum .complex (F.table e).G.Adj d 0 < F.m e := by
  obtain ⟨r,hr,hp⟩ := hp
  obtain ⟨H,hH,he⟩ := h.games r hr
  have hno (e : ℕ) (hn : ¬p e) : ∃ ε, 0 < ε ∧ (H.arena e).sound ε := by
    have hf := mt (hp e).mpr hn
    push Not at hf
    exact (he e).2.1 hf
  obtain ⟨hu,hc,hl,hs⟩ := hH.saturation p (fun e hy => (he e).1 ((hp e).mp hy)) hno
  refine ⟨H.samples,H.clique,hu,hc,hl,hs,?_⟩
  intro e d hd
  change optimum .complex (label (H.arena e).graph (number _ _)).G.Adj d 0 <
    ((H.questions e + 1 : ℕ) : ℝ)
  rw [label_optimum]
  exact (H.arena e).no_attainment (he e).2.2 hd

theorem MNYCompression.labelled (h : MNYCompression) (p : ℕ → Prop) (hp : PiTwo p) :
    ∃ (F : Samples) (c : ℕ × ℕ → ℕ), Uniform F ∧ Run Zero c ∧ Numbering F c ∧
      ∀ e, Saturated (F.table e).G (F.m e) (p e) := by
  obtain ⟨F,c,hu,hc,hl,hs,_⟩ := h.labelled_unattained p hp
  exact ⟨F,c,hu,hc,hl,hs⟩

theorem MNYCompression.saturation (h : MNYCompression) (p : ℕ → Prop) (hp : PiTwo p) :
    ∃ F, Uniform F ∧ ∀ e, Saturated (F.table e).G (F.m e) (p e) := by
  obtain ⟨F,_,hu,_,_,hs⟩ := h.labelled p hp
  exact ⟨F,hu,hs⟩

end BoundaryDomains.Effective
