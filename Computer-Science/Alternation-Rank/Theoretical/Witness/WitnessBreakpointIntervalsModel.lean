import Std

namespace NPOracle.WitnessBreakpoint

/-- Positions 0 through a, period m equal to a or a+1, rotation u,
and an even mask span d. -/
structure Rotation where
  a : Nat
  m : Nat
  u : Nat
  d : Nat
  period : m = a ∨ m = a+1
  offset : u < m
  span : d ≤ m
  even : d % 2 = 0

namespace Rotation
variable (r : Rotation)

def mask (i : Nat) : Bool :=
  let t := (i+r.u) % r.m
  decide (t < r.d ∧ t % 2 = 0)

def prediction (i : Nat) := Bool.xor (i % 2 == 1) (r.mask i)

def changeAt (i : Nat) : Prop :=
  1 ≤ i ∧ i ≤ r.a ∧ r.prediction (i-1) ≠ r.prediction i

def lo := max 1 (r.d-r.u)
def mid := r.m-r.u
def hi := min (r.a+1) (r.mid+r.d)
def count := (r.mid-r.lo) + ((r.a+1)-r.hi)
def pick (j : Nat) :=
  if j < r.mid-r.lo then r.lo+j else r.hi+(j-(r.mid-r.lo))

end Rotation
end NPOracle.WitnessBreakpoint
