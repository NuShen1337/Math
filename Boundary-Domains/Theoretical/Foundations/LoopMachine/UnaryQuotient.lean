import Theoretical.Foundations.LoopMachine.UnaryTotal
import Theoretical.Foundations.StackArithmetic.UnaryGates

/-! # Counting multiples gives total division, including division by zero -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {f g u v l : A → ℕ}

theorem NumberProgram.div (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => f x / g x) := by
  let w := fun x i => if g x ≠ 0 ∧ (i+1)*g x ≤ f x then 1 else 0
  have hb : ∀ x i, i < f x → w x i ≤ 1 := by
    intro x i _
    unfold w
    split <;> omega
  apply WordProgram.ext (u := fun x => unary (∑ i ∈ Finset.range (f x), w x i))
  · apply hf.total w (Small.const 1) hb
    intro D P π j _ hπ hi
    have hy := hπ.number hg
    have htest := (hi.succ.mul hy).leCase (hπ.number hf) (.const _ 1) (.const _ 0)
    apply (hy.zeroCase (.const _ 0) htest).ext
    intro x
    dsimp [w]
    by_cases e : g (π x) = 0 <;> simp [e]
  · intro x
    exact congrArg unary (division_tally _ _)

theorem NumberProgram.rem (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => f x % g x) :=
  (hf.sub (hg.mul (hf.div hg))).ext (fun _ => Nat.mod_eq_sub_mul_div.symm)

end BoundaryDomains.Bounded.Stack
