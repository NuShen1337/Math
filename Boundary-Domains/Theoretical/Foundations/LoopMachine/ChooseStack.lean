import Theoretical.Foundations.LoopMachine.NextScope
import Theoretical.Foundations.LoopMachine.EraseStack
import Theoretical.Foundations.LoopMachine.TimeBranch

/-! # Branching on the first symbol of a computed word -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {w u v : A → Bits}

theorem WordProgram.discard (hw : WordProgram B w) :
    Can B.mass (B.assign w) B.bank := by
  have hb : Small B.mass (fun x => (B.assign w x B.top).length) := by
    simpa only [Frame.assign,put_here] using hw.1
  apply (Can.clear hb).finish
  intro x
  rw [Frame.assign,put_twice]
  exact put_back (B.clear x _ le_rfl)

theorem WordProgram.branch (hw : WordProgram B w) (b : Option Bool)
    (hu : WordProgram B u) (hv : WordProgram B v) :
    WordProgram B (fun x => if (w x).head? = b then u x else v x) := by
  refine ⟨(hu.1.add hv.1).mono ?_,hw.2.thenDo ?_⟩
  · intro x
    dsimp only
    split <;> omega
  · apply (Can.branch B.top b (hw.discard.thenDo hu.2) (hw.discard.thenDo hv.2)).finish
    intro x
    simp only [Frame.assign,put_here]
    split <;> rfl

end BoundaryDomains.Bounded.Stack
