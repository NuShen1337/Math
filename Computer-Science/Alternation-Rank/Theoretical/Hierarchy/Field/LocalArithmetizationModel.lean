import Theoretical.Hierarchy.Field.SumCheckModel
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Polynomial.BigOperators

open scoped BigOperators Polynomial

namespace NPOracle.LocalArithmetization

/-- A local gate constraint reads finitely many named wires. Its truth table
can also describe input pinning, an accepting output, or padding constraints. -/
structure Constraint where
  arity : Nat
  wire : Fin arity → Nat
  valid : (Fin arity → Bool) → Bool

def bit {R : Type} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

/-- The multilinear extension of a Boolean truth table in its local slots. -/
def localExtension {R : Type} [CommRing R] {k : Nat}
    (table : (Fin k → Bool) → Bool) (x : Fin k → R) : R :=
  ∑ v : Fin k → Bool, if table v then ∏ i, (if v i then x i else 1 - x i) else 0

def gateValue {R : Type} [CommRing R] (c : Constraint) (x : List R) : R :=
  localExtension c.valid (fun j => x[c.wire j]?.getD 0)

/-- Evaluate a gate-constraint product without substituting the formulas of
one gate into another. A complete assignment includes the intermediate wires. -/
def traceValue {R : Type} [CommRing R] (constraints : List Constraint) (x : List R) : R :=
  (constraints.map (fun c => gateValue c x)).prod

def traceAccepted (constraints : List Constraint) (x : List Bool) : Bool :=
  constraints.all (fun c => c.valid (fun j => x[c.wire j]?.getD false))

def degreeBound (constraints : List Constraint) : Nat := (constraints.map Constraint.arity).sum

/-- Sum over the Boolean continuations of the given prefix, over any ring. -/
def booleanTailSum {R : Type} [Add R] [Zero R] [One R] (f : List R → R) (history : List R) : Nat → R
  | 0 => f history
  | n + 1 => booleanTailSum f (history ++ [0]) n + booleanTailSum f (history ++ [1]) n

def acceptedTailCount (constraints : List Constraint) (history : List Bool) : Nat → Nat
  | 0 => bit (traceAccepted constraints history)
  | n + 1 => acceptedTailCount constraints (history ++ [false]) n +
    acceptedTailCount constraints (history ++ [true]) n

/-- The true polynomial message evaluates the same constraints with X in
the current slot, ring constants in previous slots, and Boolean completions
in the remaining slots. -/
noncomputable def truthPolynomial {F : Type} [Field F] (constraints : List Constraint) (history : List F)
    (remaining : Nat) : F[X] :=
  booleanTailSum (traceValue constraints) (history.map Polynomial.C ++ [Polynomial.X]) remaining

end NPOracle.LocalArithmetization
