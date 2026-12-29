import Theoretical.Foundations.SafeZone.BranchRecognition

/-! # Decidability of the isomorphism-closed clipping class -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.zone_decision (U : UnitGraph) : Computes Zero U.zone := by
  have ht : Run Zero (fun a : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => a.1.1.1.1) :=
    Run.fst.left.left.left
  have hc := U.branch_check ht Run.fst.left.left.right Run.fst.left.right Run.fst.right Run.snd
  have hM := hc.ex_le Run.fst.left.left.order
  have hk := hM.ex_le Run.fst.left.order
  have hb := hk.ex_lt ((Run.const 2).npow (Run.snd.npair Run.snd))
  exact (hb.ex_le Run.id.order).ext (fun T => (U.zone_bounded T).symm)

end BoundaryDomains.Effective
