import Theoretical.Foundations.LoopMachine.UnaryQuotient

/-! # Bit positions and binary width via repeated halving -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {f g u v l : A → ℕ}

theorem NumberProgram.shift (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => f x >>> g x) := by
  apply hg.counted (fun x i => f x >>> i) _ hf.small
  · intro x i _
    exact Nat.shiftRight_le _ _
  · intro D P π j _ _ _ hs
    exact (hs.div (.const _ 2)).ext (fun _ => (shift_tally _ _).symm)
  · exact hf.ext (fun _ => by simp)

theorem NumberProgram.bit (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => ((f x).testBit (g x)).toNat) :=
  ((hf.shift hg).rem (.const _ 2)).ext (fun _ => (bit_tally _ _).symm)

theorem NumberProgram.width (hf : NumberProgram B f) :
    NumberProgram B (fun x => (f x).size) := by
  let w := fun x (i : ℕ) => if f x >>> i = 0 then 0 else 1
  have hb : ∀ x i, i < f x → w x i ≤ 1 := by
    intro x i _
    unfold w
    split <;> omega
  apply WordProgram.ext (u := fun x => unary (∑ i ∈ Finset.range (f x), w x i))
  · apply hf.total w (Small.const 1) hb
    intro D P π j _ hπ hi
    exact ((hπ.number hf).shift hi).zeroCase (.const _ 0) (.const _ 1)
  · exact fun x => congrArg unary (width_tally _)

end BoundaryDomains.Bounded.Stack
