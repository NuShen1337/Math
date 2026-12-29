import Statement.Foundations.FiniteDecision.Problems

/-! # Composition of polynomial reductions to real feasibility -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem Reduces.trans {A B C : Problem} (h : Reduces A B) (k : Reduces B C) :
    Reduces A C :=
  Relation.ReflTransGen.trans h k

theorem Reduces.one {A B : Problem}
    (ha : Function.Injective A.write) (hb : Function.Injective B.write)
    (f : A.Input → B.Input) (h : Nonempty (Turing.TM2ComputableInPolyTime A.write B.write f))
    (hf : ∀ x, A.yes x ↔ B.yes (f x)) : Reduces A B :=
  Relation.ReflTransGen.single (show StepReduction A B from ⟨ha,hb,f,h,hf⟩)

theorem complete_from_inversion {A : Problem} (h : InversionHardness)
    (hm : Reduces A feasibility) (hr : Reduces inversion A) : CompleteExistsReal A := by
  refine ⟨hm,fun B hb => ?_⟩
  exact Reduces.trans hb (Reduces.trans h hr)

end BoundaryDomains.FiniteTest
