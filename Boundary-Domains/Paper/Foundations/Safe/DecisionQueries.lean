import Paper.Foundations.Safe.OracleCriteria
import Theoretical.Foundations.Oracle.JumpClosed

/-! # The remaining second-level decision problem -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem threshold_equal : Computes Zero (fun p : Threshold × Threshold => p.1 = p.2) := by
  exact Computes.pair_eq (Run.fst.left.geq Run.snd.left) (Run.fst.right.qeq Run.snd.right)

theorem soft_jump_levels (q : Computes Zero query) :
    (Measures jump Graph.a ↔ PiTwo Low) ∧
    (Measures jump Graph.a ↔ PiTwo Perfect) ∧
    (Measures jump Graph.a ↔ PiTwo Equality) := by
  have hx : Run jump jump := Run.oracle
  have hl := (soft_co_low q hx).trans (post_two threshold_equal).symm
  refine ⟨hl, ⟨?_, fun h => hl.mpr (low_perfect.piTwo h)⟩,
    ⟨?_, fun h => hl.mpr (low_equality.piTwo h)⟩⟩
  · exact fun h => (post_two threshold_equal).mpr ((soft_co_perfect q hx).mp h)
  · exact fun h => (post_two (Run.fst.geq Run.snd)).mpr ((soft_co_equality q hx).mp h)

end BoundaryDomains.Effective
