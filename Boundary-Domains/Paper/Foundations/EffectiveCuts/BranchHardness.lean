import Paper.Foundations.EffectiveCuts.EffectiveCorrection
import Paper.Foundations.EffectiveCuts.SaturationManyOne
import Theoretical.Foundations.EffectiveCuts.DualLevels
import Paper.Foundations.EffectiveCuts.GapTest

/-! # Connected outputs with a computable optimum at every order -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem UnitGraph.fixed_program (U : UnitGraph) (h : MNYCompression)
    {δ : ℚ} (hδ : 0 < δ) (p : ℕ → Prop) (hp : PiTwo p) :
    ∃ (Y : ℕ → Graph) (M : ℕ → ℕ), Run Zero Y ∧ Run Zero M ∧
      ∀ e, U.zone (Y e) ∧ (Y e).G.Connected ∧ Clip.plateau (Y e).G (M e) ∧
        (Y e).A = M e ∧ (p e ↔ GapAt δ (Y e)) := by
  obtain ⟨F,hu,hs⟩ := h.scores p hp
  obtain ⟨Y,M,hy,hm,he⟩ := U.shift hδ.le hu.graph hu.count
  refine ⟨Y,M,hy,hm,fun e => ?_⟩
  obtain ⟨hz,hc,hp,ha,hv⟩ := he e
  refine ⟨hz,hc,hp,ha,?_⟩
  have hd : (0:ℝ) < δ := by exact_mod_cast hδ
  rw [GapAt,hv,(hs e).2.2.2,le_max_iff,or_iff_right (not_le.mpr hd)]
  have hl := (hs e).2.1
  constructor <;> intro hh <;> linarith

theorem fixed_gap_hardness (h : MNYCompression) {δ : ℚ} (hδ : 0 < δ) :
    HardPiTwo (GapAt δ) := by
  obtain ⟨U⟩ := unit_graph_exists
  intro p hp
  obtain ⟨Y,_,hy,_,he⟩ := U.fixed_program h hδ p hp
  exact ⟨Y,hy,fun e => (he e).2.2.2.2⟩

theorem fixed_gap_complete (h : MNYCompression) (q : Computes Zero query)
    {δ : ℚ} (hδ : 0 < δ) :
    CompletePiTwo (GapAt δ) ∧ CompleteSigmaTwo (fun T => ¬ GapAt δ T) := by
  have hp : CompletePiTwo (GapAt δ) := ⟨fixed_gap_level q δ,fixed_gap_hardness h hδ⟩
  exact ⟨hp,hp.negative⟩

end BoundaryDomains.Effective
