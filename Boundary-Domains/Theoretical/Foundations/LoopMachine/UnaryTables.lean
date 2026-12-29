import Theoretical.Foundations.LoopMachine.BitColumns

/-! # Executing each operation in the bounded language -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {f g u v l : A → ℕ}

theorem NumberProgram.gate (op : Op) (hf : NumberProgram B f) (hg : NumberProgram B g) :
    NumberProgram B (fun x => op.apply (f x) (g x)) := by
  cases op
  · exact hf.add hg
  · exact hf.sub hg
  · exact hf.mul hg
  · exact hf.div hg
  · exact hf.rem hg
  · exact hf.same hg
  · exact hf.lt hg
  · exact hf.bit hg
  · exact hf.width

end BoundaryDomains.Bounded.Stack
