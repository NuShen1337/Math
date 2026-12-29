import Theoretical.Foundations.EffectiveCuts.BranchRuns
import Theoretical.Foundations.EffectiveCuts.BranchLayout
import Paper.Foundations.Clipping.IsolatedBranch
import Paper.Foundations.Resources.Interior
import Paper.Foundations.Resources.Queries
import Theoretical.Foundations.Tables.Endpoints

/-! # Exact values and gaps under labelled graph operations -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Graph.gap (T : Graph) : T.v = T.a - T.A := by
  rfl

theorem Graph.le_soft (T : Graph) : T.A ≤ T.a := by
  exact strict_le_soft _ _

theorem Graph.nonneg (T : Graph) : 0 ≤ T.a := by
  refine le_trans ?_ T.le_soft
  exact (optimum_nonnegative .complex T.G.Adj 1 le_rfl).trans (optimum_le_envelope _ _ (by decide) le_rfl)

theorem Graph.gap_nonneg (T : Graph) : 0 ≤ T.v := by
  exact sub_nonneg.mpr T.le_soft

theorem Graph.union_soft (T U : Graph) : (T.union U).a = T.a + U.a := by
  unfold Graph.a Graph.union
  rw [label_soft, Clip.soft_add]

theorem Graph.union_strict (T U : Graph) : (T.union U).A = T.A + U.A := by
  unfold Graph.A Graph.union
  rw [label_strict, Clip.strict_add]

theorem Graph.union_gap (T U : Graph) : (T.union U).v = T.v + U.v := by
  rw [gap, union_soft, union_strict, gap, gap]
  ring

theorem Graph.copies_soft (T : Graph) (k : ℕ) : (T.copies k).a = k * T.a := by
  unfold Graph.a Graph.copies
  rw [label_soft, Clip.soft_repeat]

theorem Graph.copies_strict (T : Graph) (k : ℕ) : (T.copies k).A = k * T.A := by
  unfold Graph.A Graph.copies
  rw [label_strict, Clip.strict_repeat]

theorem Graph.empty_soft (m : ℕ) : (Graph.empty m).a = m := by
  exact (Clip.isolated_endpoints m .complex).2

end BoundaryDomains.Effective
