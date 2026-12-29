import Theoretical.Foundations.LoopMachine.TapeLoops

/-! # Every bounded expression has a polynomial-time stack program -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

theorem evaluate (c : Code) {A : Type} {B : Frame A} {s : A → Tape}
    (h : Available B s) : NumberProgram B (fun x => c.eval (s x)) := by
  induction c generalizing A with
  | literal n => exact .const _ n
  | length => exact h.word.size
  | slot j => exact h.slots j
  | read i ih => exact h.read (ih h)
  | gate op a b ha hb => exact .gate op (ha h) (hb h)
  | total n body hn hb => exact h.total (hn h) body hb
  | carry n m z c hn hm hz hc => exact h.carry (hn h) (hm h) (hz h) c hc

end BoundaryDomains.Bounded.Stack
