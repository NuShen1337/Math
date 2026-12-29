import Statement.Foundations.Busy.ShiftData
import Theoretical.Foundations.Busy.TimeBound
import Theoretical.Foundations.Busy.SizeSignal

/-! # Uniform specialization of the self-indexed base test -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {F : Samples}

theorem Uniform.failure_run (h : Uniform F) (q : Computes Zero query) :
    Computes Zero F.stopOnFailure := by
  exact (finish_test.comp (Run.fst.unpair.right.pair Run.snd)).and
    ((h.tests q Run.fst.left Run.snd).not.all_le Run.snd)

theorem Uniform.reflect_program (h : Uniform F) (q : Computes Zero query) :
    ∃ c, ∀ e, Halt (Nat.pair c e) ↔
      ∃ t, Finishes e t ∧ ∀ d ≤ t, ¬F.test (Nat.pair c e) d := by
  obtain ⟨c,hc⟩ := search_halt (h.failure_run q)
  exact ⟨c,fun e => by simpa only [Samples.stopOnFailure,Nat.unpair_pair] using hc e⟩

theorem Uniform.strict_run (h : Uniform F) (q : Computes Zero query) :
    Computes Zero F.strictTarget := by
  exact q.comp ((h.base.comp Run.fst.unpair.right).pair
    (Run.snd.pair ((Run.const 0).pair ((Run.const 8).qmul
      (h.count.comp Run.fst.unpair.right).toRat))))

theorem Uniform.overhead_run (h : Uniform F) (c : ℕ) : Run Zero (F.overhead c) := by
  exact (length_run.nmax h.size).comp ((Run.const c).npair Run.id)

theorem search_length_run (c : ℕ) : Run Zero (searchLength c) := by
  exact length_run.comp ((Run.const c).npair Run.id)

end BoundaryDomains.Effective
