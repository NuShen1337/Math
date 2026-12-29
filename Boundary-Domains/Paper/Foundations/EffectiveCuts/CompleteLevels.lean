import Paper.Foundations.RealInput.RealOrder
import Paper.Foundations.EffectiveCuts.PositiveGapBounds
import Paper.Foundations.EffectiveCuts.DyadicComparisons
import Paper.Foundations.EffectiveCuts.BranchHardness

/-! # The threshold and equality classifications -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem fixed_positive_rational (h : MNYCompression) (r : RealInput.Ordinary)
    {δ : ℚ} (hδ : 0 < δ) :
    CompletePiTwo (GapAt δ) ∧ CompleteSigmaTwo (fun T => ¬ GapAt δ T) ∧
      ∀ p : ℕ → Prop, PiTwo p →
        ∃ (Y : ℕ → Graph) (M : ℕ → ℕ), Run Zero Y ∧ Run Zero M ∧
          ∀ e, (Y e).G.Connected ∧ Clip.plateau (Y e).G (M e) ∧
            (Y e).A = M e ∧ (p e ↔ GapAt δ (Y e)) := by
  obtain ⟨U⟩ := unit_graph_exists
  obtain ⟨hp,hn⟩ := fixed_gap_complete h (RealInput.finite_order r) hδ
  refine ⟨hp,hn,fun p hp => ?_⟩
  obtain ⟨Y,M,hy,hm,he⟩ := U.fixed_program h hδ p hp
  exact ⟨Y,M,hy,hm,fun e => (he e).2⟩

theorem other_cuts (h : MNYCompression) (r : RealInput.Ordinary) :
    CompletePiTwo StrictEqual ∧ CompletePiTwo FullPartition ∧ CompletePiTwo Saturates ∧
    (HardPiTwo Equality ∧ PiThree Equality) ∧
    (HardSigmaTwo PositiveGap ∧ SigmaThree PositiveGap) ∧
    (HardPiTwo Perfect ∧ PiThree Perfect) := by
  have q := RealInput.finite_order r
  exact ⟨⟨strict_equal_level q,strict_equal_hardness h⟩,⟨partition_level q,partition_hardness h⟩,
    ⟨saturation_level q,saturation_hardness h⟩,⟨equality_hardness h,equality_level q⟩,
    ⟨positive_gap_hardness h,positive_gap_level q⟩,⟨perfect_hardness h,perfect_level q⟩⟩

end BoundaryDomains.Effective
