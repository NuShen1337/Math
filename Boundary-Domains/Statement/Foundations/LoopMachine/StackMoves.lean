import Statement.Foundations.LoopMachine.StackSteps

/-! # Stack transfer commands with one or two destinations -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

def shiftOne (i j : ℕ) (count : Bool) : Command :=
  .seq (if count then .push j true else .read i j) (.pop i)

def shiftTwo (i j k : ℕ) : Command :=
  .seq (.read i j) (.seq (.read i k) (.pop i))

def revBits (count : Bool) (u : Bits) : Bits :=
  if count then List.replicate u.length true else u.reverse

end BoundaryDomains.Bounded.Stack
