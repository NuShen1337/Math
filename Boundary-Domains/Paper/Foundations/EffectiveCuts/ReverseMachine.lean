import Theoretical.Foundations.EffectiveCuts.UnitPacking
import Paper.Foundations.Clipping.ReverseGap
import Paper.Foundations.EffectiveCuts.BranchValue

/-! # The reversed signal on numbered inputs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.reversed (U : UnitGraph) (T : Graph) (m : ℕ) (hm : T.a ≤ m) :
    let Z := U.reverse T m
    Z.G.Connected ∧ Z.a = m + (U.cap:ℝ) ∧ Z.v = min 1 ((m:ℝ) - T.A) := by
  obtain ⟨hc,hs,hg⟩ := Clip.reverse_signal U.values T.G hm
  unfold reverse Graph.union
  rw [label_join_both]
  refine ⟨(label_connected _ _).mpr hc,(label_soft _ _ _).trans hs,?_⟩
  unfold Graph.v Clip.gap
  rw [label_soft,label_strict]
  exact hg

theorem UnitGraph.equality_signal (U : UnitGraph) (T : Graph) (m : ℕ) (hm : T.a ≤ m) :
    Equality (U.reverse T m) ↔ T.A = m := by
  unfold Equality
  rw [(U.reversed T m hm).2.2]
  have h := T.le_soft.trans hm
  constructor
  · intro e
    by_contra ne
    have h' := lt_of_le_of_ne h ne
    exact (ne_of_gt (lt_min (by norm_num) (sub_pos.mpr h'))) e
  · intro e
    rw [e]
    norm_num

end BoundaryDomains.Effective
