import Paper.Foundations.EffectiveCuts.PartitionHardness
import Theoretical.Foundations.EffectiveCuts.DualLevels
import Paper.Foundations.EffectiveCuts.ThresholdLevels
import Paper.Foundations.EffectiveCuts.UnitValues

/-! # Positive gaps as complements of the hard equality test -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem equality_hardness (h : MNYCompression) : HardPiTwo Equality := by
  obtain ⟨U⟩ := unit_graph_exists
  intro p hp
  obtain ⟨Y,hy,he⟩ := U.reverse_program h p hp
  exact ⟨Y,hy,fun e => (he e).2⟩

theorem gap_positive_iff (T : Graph) : PositiveGap T ↔ ¬ Equality T := by
  exact ⟨ne_of_gt,fun h => lt_of_le_of_ne T.gap_nonneg (Ne.symm h)⟩

theorem positive_gap_hardness (h : MNYCompression) : HardSigmaTwo PositiveGap := by
  exact (equality_hardness h).negative gap_positive_iff

theorem positive_gap_level (q : Computes Zero query) : SigmaThree PositiveGap := by
  exact (equality_level q).ext (fun T => by rw [gap_positive_iff,not_not])

end BoundaryDomains.Effective
