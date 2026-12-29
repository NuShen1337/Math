import Paper.Foundations.EffectiveCuts.GapTest
import Theoretical.Foundations.Oracle.PiThreeLogic

/-! # Upper bounds for equality and the limiting upper cut -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem levels_iff {u v : ℝ} : u ≤ v ↔ ∀ j, ¬ v + dyadic j ≤ u := by
  constructor
  · intro h j
    exact not_le.mpr (h.trans_lt (lt_add_of_pos_right _ (dyadic_pos _)))
  · intro h
    by_contra! h'
    obtain ⟨j,hj⟩ := dyadic_small (sub_pos.mpr h')
    exact h j (by linarith)

theorem low_level (q : Computes Zero query) : PiThree Low := by
  have ht : Run Zero (fun z : Threshold × ℕ => (1/2:ℚ)^z.2) :=
    (Run.const (1/2:ℚ)).qpow Run.snd
  have hh := (high_level q).comp (Run.fst.left.pair (Run.fst.right.qadd ht))
  apply (PiThree.of_negatives hh).ext
  intro p
  rw [Low,levels_iff]
  apply forall_congr'
  intro j
  change (¬ ((p.2 + (1/2:ℚ)^j : ℚ):ℝ) ≤ p.1.a) ↔ _
  push_cast
  exact Iff.rfl

theorem perfect_level (q : Computes Zero query) : PiThree Perfect := by
  exact ((low_level q).and (high_level q).piThree).ext
    (fun _ => le_antisymm_iff.symm)

theorem equality_level (q : Computes Zero query) : PiThree Equality := by
  have ht : Run Zero (fun z : Graph × ℕ => (1/2:ℚ)^z.2) :=
    (Run.const (1/2:ℚ)).qpow Run.snd
  have hh := (gap_level q).comp (Run.fst.pair ht)
  apply (PiThree.of_negatives hh).ext
  intro T
  change (∀ j, ¬(((1/2:ℚ)^j:ℚ):ℝ) ≤ T.v) ↔ T.v = 0
  have hnonneg : 0 ≤ T.v := sub_nonneg.mpr (strict_le_soft _ _)
  rw [le_antisymm_iff, and_iff_left hnonneg,levels_iff]
  simp only [zero_add,dyadic]
  push_cast
  exact Iff.rfl

end BoundaryDomains.Effective
