import Paper.ActivationModel
import Mathlib.Data.Fintype.Pi

namespace NPOracle.AntichainCost

variable {n : Nat} {i : Fin n} (G : SignedDAG n)

def Minimal (xs : List (History i)) : Prop :=
  xs.Pairwise fun x y => ¬ LocalLE G i x y ∧ ¬ LocalLE G i y x

def Covers (xs : List (History i)) (p : History i) : Prop :=
  ∃ x ∈ xs, LocalLE G i x p

variable (cmp : History i → History i → Bool)
  (correct : ∀ x y, cmp x y = true ↔ LocalLE G i x y)

/-- Count one local comparison at each visited entry. -/
def lookup (p : History i) : List (History i) → Bool × Nat
  | [] => (false, 0)
  | x :: xs =>
    if cmp x p then (true, 1)
    else
      let r := lookup p xs
      (r.1, r.2 + 1)

def prune (p : History i) : List (History i) → List (History i) × Nat
  | [] => ([], 0)
  | x :: xs =>
    let r := prune p xs
    (if cmp p x then r.1 else x :: r.1, r.2 + 1)

def update (p : History i) (xs : List (History i)) : List (History i) × Nat :=
  let r := lookup cmp p xs
  if r.1 then (xs, r.2)
  else
    let s := prune cmp p xs
    (p :: s.1, r.2 + s.2)

def project (x : History i) (j : Parent G i) := x j.val

/-- Scan a supplied parent list. Each row reads both sign bits and both
history bits, even when an earlier row already refuted the comparison. -/
def scan [DecidablePred (G.pos i)] [DecidablePred (G.neg i)]
    (p q : History i) : List (Parent G i) → Bool × Nat
  | [] => (true, 0)
  | j :: js =>
    let a := decide (G.pos i j.val)
    let b := decide (G.neg i j.val)
    let x := p j.val
    let y := q j.val
    let r := scan p q js
    ((!a || !x || y) && (!b || !y || x) && r.1, 4 + r.2)

def compareParents [DecidablePred (G.pos i)] [DecidablePred (G.neg i)]
    (js : List (Parent G i)) (p q : History i) : Bool :=
  (scan G p q js).1

end NPOracle.AntichainCost
