import Statement.Foundations.FiniteTest.OrderQuery
import Theoretical.Foundations.Busy.LabelPadding

/-! # A decidable test at the base window -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {F : Samples} {u v : A → ℕ}

theorem Uniform.tests (h : Uniform F) (q : Computes Zero query)
    (hu : Run Zero u) (hv : Run Zero v) :
    Computes Zero (fun a => F.test (u a) (v a)) := by
  have he : Run Zero (fun a => (8:ℚ) * (F.m (u a) : ℚ) - 2) :=
    ((Run.const 8).qmul (h.count.comp hu).toRat).qsub (.const 2)
  have hr := radius_run.comp (h.size.comp hu)
  refine (q.comp ((h.base.comp hu).pair (hv.pair (hr.pair he)))).ext ?_
  intro a
  dsimp [query,Samples.test]
  simp only [radius_nonneg,true_and]
  push_cast
  exact Iff.rfl

end BoundaryDomains.Effective
