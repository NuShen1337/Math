import Theoretical.Foundations.LoopMachine.RegisterLoop

/-! # Looking up an input bit through successive tails -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {w : A → Bits} {n : A → ℕ}

theorem WordProgram.drop (hw : WordProgram B w) (hn : NumberProgram B n) :
    WordProgram B (fun x => (w x).drop (n x)) := by
  apply WordProgram.counted hn (fun x i => (w x).drop i) _ hw.1
  · intro x i _
    simp
  · intro D P π j _ _ _ hv
    apply hv.tail.ext
    intro x
    rw [← List.drop_one,List.drop_drop]
  · exact hw.ext (fun _ => by simp)

theorem WordProgram.head (hw : WordProgram B w) :
    NumberProgram B (fun x => ((w x).head?.getD false).toNat) := by
  apply (hw.branch (some true) (.literal _ [true]) (.nil _)).ext
  intro x
  dsimp only
  cases (w x).head? with
  | none => rfl
  | some b => cases b <;> rfl

theorem WordProgram.atIndex (hw : WordProgram B w) (hn : NumberProgram B n) :
    NumberProgram B (fun x => ((w x)[n x]?.getD false).toNat) := by
  apply (hw.drop hn).head.ext
  intro x
  simp [List.head?_eq_getElem?]

end BoundaryDomains.Bounded.Stack
