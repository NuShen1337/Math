import Paper.Foundations.Safe.OracleCriteria
import Paper.Foundations.Safe.UniformWindow
import Paper.Foundations.Safe.SafetyReadout

/-! # The four criteria for uniform soft evaluation above the jump -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem safe_equivalence (U : UnitGraph) (q : Computes Zero query) (hx : Run X jump) :
    (Measures X Graph.a ↔ Safe U X) ∧
    (Measures X Graph.a ↔ Lists X (fun p => ¬Low p)) ∧
    (Measures X Graph.a ↔ Lists X (fun p => ¬Perfect p)) ∧
    (Measures X Graph.a ↔ Lists X (fun T => ¬Equality T)) := by
  exact ⟨⟨fun ha => ha.safe q hx,fun hs => hs.measure q hx⟩,
    soft_co_low q hx,soft_co_perfect q hx,soft_co_equality q hx⟩

end BoundaryDomains.Effective
