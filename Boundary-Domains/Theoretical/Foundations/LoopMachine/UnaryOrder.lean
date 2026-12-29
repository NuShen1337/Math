import Theoretical.Foundations.LoopMachine.UnarySum

/-! # Selection using unary integer comparisons -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {f g u v l : A → ℕ}

theorem NumberProgram.leCase (hf : NumberProgram B f) (hg : NumberProgram B g)
    (hu : NumberProgram B u) (hv : NumberProgram B v) :
    NumberProgram B (fun x => if f x ≤ g x then u x else v x) := by
  apply ((hf.sub hg).zeroCase hu hv).ext
  intro x
  simp [Nat.sub_eq_zero_iff_le]

theorem NumberProgram.min (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => min (f x) (g x)) :=
  (hf.leCase hg hf hg).ext (fun _ => (min_def _ _).symm)

theorem NumberProgram.same (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => if f x = g x then 1 else 0) := by
  have hz := NumberProgram.const B 0
  apply (hf.leCase hg (hg.leCase hf (.const _ 1) hz) hz).ext
  intro x
  split_ifs <;> omega

theorem NumberProgram.lt (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => if f x < g x then 1 else 0) := by
  apply (hf.succ.leCase hg (.const _ 1) (.const _ 0)).ext
  intro x
  simp [Nat.succ_le_iff]

end BoundaryDomains.Bounded.Stack
