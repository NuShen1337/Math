import Statement.Inverse.CounterCode.DelayCode
import Statement.Inverse.CounterCode.MachineData

/-! # Rows of a printing run and their absolute end times -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

def span (S : ℕ → File) (i : ℕ) := 3*S i 0+1+2*S (i+1) 0

def dates (S : ℕ → File) : ℕ → ℕ
  | 0 => span S 0+1
  | i+1 => (dates S i+1)+(span S (i+1)+1)

structure Stream (p : Cmd) (D : ℕ → ℕ) (W : ℕ → List Action) (S : ℕ → File) : Prop where
  zero : S 0=fun _ => 0
  run : ∀ i, Exec p (S i) (S (i+1)) (span S i) ((W i).flatMap letters)
  wait : ∀ i, delay D i (S i 0) ≤ S (i+1) 0

def readWord (g : ℕ → Mark) (a n : ℕ) := (slice g a n).flatMap (fun m => letters m.act)

structure Typed (g : ℕ → Mark) (T D : ℕ → ℕ) (W : ℕ → List Action) : Prop where
  valid : Printed g T
  enough : ∀ i, D i ≤ T i
  separation : ∀ i, (i+2)^3*(T i+1) ≤ T (i+1)
  word : ∀ i, readWord g (start T i) (duration T i)=(W i).flatMap letters
  quiet : ∀ i, (g (T i)).act=.pause

end BoundaryDomains.Counter
