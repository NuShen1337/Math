import Statement.Foundations.Safe.PredicatesForCuts
import Paper.Foundations.Safe.WindowLower
import Theoretical.Foundations.Oracle.PiLogic

/-! # Enumerability of the open cut and the exact strict threshold -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem strict_level (q : Computes Zero query) : PiTwo StrictHigh := by
  have ht : Run Zero (fun z : Threshold × ℕ => (1/2:ℚ)^z.2) :=
    (Run.const (1/2:ℚ)).qpow Run.snd
  have hr := (strict_lower q).comp (Run.fst.left.pair (Run.fst.right.qsub ht))
  apply (PiTwo.of_all hr).ext
  intro p
  have e : StrictHigh p ↔ ∀ j, (p.2:ℝ) - dyadic j < p.1.A := by
    constructor
    · intro h j
      exact (sub_lt_self _ (dyadic_pos j)).trans_le h
    · intro h
      by_contra hn
      obtain ⟨j,hj⟩ := dyadic_small (sub_pos.mpr (lt_of_not_ge hn))
      linarith [h j]
  rw [e]
  simp only [dyadic]
  push_cast
  exact Iff.rfl

theorem strict_equal_level (q : Computes Zero query) : PiTwo StrictEqual := by
  refine ((strict_level q).and (strict_lower q).compl_piTwo).ext ?_
  intro p
  exact ⟨fun h => le_antisymm (not_lt.mp h.2) h.1,
    fun h => ⟨(show p.1.A = (p.2:ℝ) from h).ge,not_lt.mpr (show p.1.A = (p.2:ℝ) from h).le⟩⟩

end BoundaryDomains.Effective
