import Theoretical.Hierarchy.Advice.BatchAdviceModel
import Theoretical.Hierarchy.Advice.FiniteConcentrationModel

namespace NPOracle.BatchAdvice

/-- A polynomial sample length for fixing one advice tape for every input
of at most the specified Boolean encoding length. -/
def adviceTapeCount (inputBits queryCount : Nat) : Nat :=
  4800 * (inputBits + 1) * queryCount ^ 2

noncomputable def boundedScore {Input Tape : Type} (label : Input → Bool) {q : Nat}
    (answer : Input → Tape → Fin q → Bool)
    (out : Input → Tape → (Fin q → Bool) → Bool) (x : Input) (tape : Tape) : ℝ :=
  if out x tape (answer x tape) = label x then 1 else 0

noncomputable def yesScore {Input Tape : Type} {q : Nat} (answer : Input → Tape → Fin q → Bool)
    (x : Input) (tape : Tape) : ℝ :=
  (eventCount (Fin q) (fun j => answer x tape j = true) : ℝ) / q

end NPOracle.BatchAdvice
