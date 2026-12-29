import Paper.Foundations.Padded.FourCopies
import Theoretical.Foundations.TwoPlayers.SeparateInput
import Theoretical.Foundations.RetainedCode.CompletePrint
import Paper.Foundations.Retained.TrimWindow
import Theoretical.Foundations.GameCoding.LabelOutputs
import Statement.Foundations.GameCoding.LiteratureGames
import Paper.Foundations.Busy.WindowWitness
import Theoretical.Foundations.Busy.ProgramGraphRun

/-! # Full two-list games print all question-answer pairs and no additional vertex -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem separate.dimensions (hs : separate (H.arena e)) :
    H.listed.m e = H.questions e ∧
      (H.listed.table e).n = H.questions e * H.answers e := by
  have ht : H.listed.table e = H.keptGraph e := ite_eq_left hs.survives
  refine ⟨ite_eq_left hs.survives,?_⟩
  rw [ht]
  change H.before e (H.width e) = _
  rw [← H.kept_count,hs.all_vertices,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin]

theorem PrintedGames.separated_listed (h : PrintedGames H)
    (hs : ∀ e, separate (H.arena e))
    (hy : ∀ e, Halt e → (H.arena e).perfect)
    (hn : ∀ e, ¬Halt e → (H.arena e).sound (1/2)) :
    Separated H.listed := by
  refine ⟨h.listed_uniform,fun e => ?_⟩
  have ha := (hs e).survives
  have ht : H.listed.table e = H.keptGraph e := ite_eq_left ha
  obtain ⟨v,hv,_⟩ := H.kept_numbering e
  rw [ht,hv,(hs e).dimensions.1]
  exact transfer_constant v ((H.arena e).trimmed_constant e
    ((H.survive_iff e).mp ha) (hy e) (hn e))

/-- The same numbered graphs satisfy the one-half endpoint gap and the
small-window bounds. The endpoint gap uses soundness before the window loss. -/
theorem MIPHalting.listed_gap_inputs (g : MIPHalting) :
    ∃ H : Games, PrintedGames H ∧ (∀ e, separate (H.arena e)) ∧ Separated H.listed ∧
      (∀ e, let X := H.listed.table e
        H.listed.m e = H.questions e ∧ 0 < H.questions e ∧
        X.n = H.questions e * H.answers e ∧ 0 < X.n ∧
        (Halt e → X.A = (H.questions e:ℝ) ∧ X.a = (H.questions e:ℝ) ∧
          ∃ d, 0 < d ∧ X.S d 0 = (H.questions e:ℝ)) ∧
        (¬Halt e → X.A ≤ X.a ∧ X.a ≤ (H.questions e:ℝ)-1/2)) ∧
      Run Zero H.listedLabel ∧ Numbering H.listed H.listedLabel ∧
      Run Zero (fun u : ℕ × ℕ => H.listed.pad u.1 u.2) := by
  obtain ⟨H,hH,he⟩ := g.games
  have hs := hH.separated_listed (fun e => (he e).1) (fun e => (he e).2.1)
    (fun e => (he e).2.2)
  refine ⟨H,hH,fun e => (he e).1,hs,?_,hH.listed_label,H.listed_numbering,
    hH.listed_uniform.padded⟩
  intro e
  obtain ⟨hsep, _, hno⟩ := he e
  obtain ⟨hm, hn⟩ := hsep.dimensions
  have h := hs.witness e
  rw [hm] at h
  have hn' := h.size_pos
  rw [Fintype.card_fin] at hn'
  have hle : (H.listed.table e).A ≤ (H.listed.table e).a := strict_le_soft _ _
  refine ⟨hm, h.cap_pos, hn, hn', ?_, fun hh => ⟨hle, ?_⟩⟩
  · intro hh
    obtain ⟨d, hd, hd'⟩ := h.yes hh
    have ha : (H.listed.table e).a = (H.questions e : ℝ) := h.soft_yes hh
    refine ⟨(hle.trans_eq ha).antisymm ?_, ha, d, hd, hd'⟩
    exact hd'.ge.trans (optimum_le_envelope _ _ hd (le_refl 0))
  · have ht : H.listed.table e = H.keptGraph e := ite_eq_left hsep.survives
    obtain ⟨v,hv,_⟩ := H.kept_numbering e
    rw [ht, hv, Graph.a, label_soft]
    exact Arena.trimmed_limited (hno hh)

theorem MIPHalting.listed_inputs (g : MIPHalting) :
    ∃ H : Games, PrintedGames H ∧ (∀ e, separate (H.arena e)) ∧ Separated H.listed ∧
      Run Zero H.listedLabel ∧ Numbering H.listed H.listedLabel ∧
      Run Zero (fun u : ℕ × ℕ => H.listed.pad u.1 u.2) := by
  obtain ⟨H,hH,hs,h,_,hrest⟩ := g.listed_gap_inputs
  exact ⟨H,hH,hs,h,hrest⟩

theorem Games.retained_interval (hs : separate (H.arena e))
    (h : Separated H.listed) (hn : H.listed.N e ≤ n) :
    let T := H.listed.pad e n
    T.n = n ∧ T.G.Connected ∧ T.a = T.A ∧
    T.A = (if Halt e then 8*(H.questions e:ℝ) else 8*(H.questions e:ℝ)-3) ∧
    (∀ z, 0 ≤ z → z ≤ 1/(4*(n:ℝ)) → T.B z = T.A) ∧
    ∃ d, 0 < d ∧ T.S d 0 = T.A := by
  refine ⟨H.listed.pad_order hn,h.connected e n,h.soft_score e n,?_,?_,h.pad_hit e n⟩
  · rw [h.true_score,hs.dimensions.1]
    rfl
  · intro z hz hw
    have hz' : z ≤ (radius n : ℝ) := by
      unfold radius
      push_cast
      exact hw
    exact le_antisymm ((envelope_mono _ _ hz hz').trans_eq (h.flat hn))
      (envelope_mono _ _ le_rfl hz)

end BoundaryDomains.Effective
