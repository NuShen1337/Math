import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace NPOracle.TodaCountLift

/-- A positive counting polynomial. The four cubic terms and three
quartic terms can be represented by disjoint choices of a count witness. -/
def lift (m : Nat) : Nat := 4 * m ^ 3 + 3 * m ^ 4

def iterateLift : Nat → Nat → Nat
  | 0, m => m
  | t + 1, m => lift (iterateLift t m)

def decode (modulus total : Nat) : Nat := (modulus - total % modulus) % modulus

end NPOracle.TodaCountLift
