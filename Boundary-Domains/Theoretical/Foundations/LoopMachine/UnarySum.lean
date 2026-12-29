import Theoretical.Foundations.LoopMachine.RegisterLoop

/-! # Unary addition, truncated subtraction and multiplication -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {f g u v l : A → ℕ}

theorem NumberProgram.add (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => f x + g x) := by
  apply hg.counted (fun x i => f x+i) hf (hf.small.add hg.small)
  · exact fun _ _ hi => Nat.add_le_add_left hi _
  · intro D P π j _ _ _ hv
    exact hv.succ

theorem NumberProgram.sub (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => f x - g x) := by
  apply hg.counted (fun x i => f x-i) hf hf.small
  · exact fun _ _ _ => Nat.sub_le _ _
  · intro D P π j _ _ _ hv
    exact hv.prev.ext (fun _ => by omega)

theorem NumberProgram.mul (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => f x * g x) := by
  apply hg.counted (fun x i => f x*i) _ (hf.small.mul hg.small)
  · exact fun _ _ hi => Nat.mul_le_mul_left _ hi
  · intro D P π j _ ha _ hv
    exact (hv.add (ha.number hf)).ext (fun _ => (Nat.mul_succ _ _).symm)
  · exact (NumberProgram.const B 0).ext (fun _ => (Nat.mul_zero _).symm)

end BoundaryDomains.Bounded.Stack
