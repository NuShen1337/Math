import Statement.Foundations.Safe.WindowInputs
import Theoretical.Foundations.FiniteTest.CapRun
import Theoretical.Foundations.FiniteTest.QueryRun

/-! # Rational finite-order and finite-budget procedures -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {T : A → Graph} {u : A → ℕ} {z : A → ℚ}

theorem Run.finite_value (hT : Run X T) (hu : Run X u) (hz : Run X z)
    (h : Computes Zero query) : Run X (fun a => value (T a,u a,z a)) := by
  exact (value_run h).lift.comp (hT.pair (hu.pair hz))

theorem Run.finite_cap (hT : Run X T) (hu : Run X u) (hz : Run X z)
    (h : Computes Zero query) : Run X (fun a => cap (T a,u a,z a)) := by
  exact (cap_run h).lift.comp (hT.pair (hu.pair hz))

end BoundaryDomains.Effective
