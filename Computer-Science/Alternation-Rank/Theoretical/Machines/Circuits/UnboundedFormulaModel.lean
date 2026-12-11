import Theoretical.Machines.Circuits.BinaryFormulaModel

namespace NPOracle

/-- AND and OR each count as one gate, regardless of their finite fan-in. -/
inductive UnboundedFormula (α : Type) where
  | literal (value : Bool)
  | input (wire : α)
  | neg (term : UnboundedFormula α)
  | all {n : Nat} (arguments : Fin n → UnboundedFormula α)
  | any {n : Nat} (arguments : Fin n → UnboundedFormula α)

namespace UnboundedFormula

variable {α : Type}

def lower : UnboundedFormula α → BoolFormula α
  | .literal b => .literal b
  | .input a => .input a
  | .neg p => .neg (lower p)
  | @all _ n args => BoolFormula.all ((List.finRange n).map fun i => lower (args i))
  | @any _ n args => BoolFormula.any ((List.finRange n).map fun i => lower (args i))

def eval (v : α → Bool) (p : UnboundedFormula α) : Bool := p.lower.eval v

def size : UnboundedFormula α → Nat
  | .literal _ | .input _ => 1
  | .neg p => 1 + size p
  | @all _ n args | @any _ n args => 1 + ((List.finRange n).map fun i => size (args i)).sum

def depth : UnboundedFormula α → Nat
  | .literal _ | .input _ => 0
  | .neg p => 1 + depth p
  | @all _ n args | @any _ n args => 1 + ((List.finRange n).map fun i => depth (args i)).foldr max 0

def both (p q : UnboundedFormula α) : UnboundedFormula α := .all (Fin.cons p (fun _ : Fin 1 => q))

def either (p q : UnboundedFormula α) : UnboundedFormula α := .any (Fin.cons p (fun _ : Fin 1 => q))

def agree (p q : UnboundedFormula α) : UnboundedFormula α :=
  either (both p q) (both (.neg p) (.neg q))

def xor (p q : UnboundedFormula α) : UnboundedFormula α :=
  either (both (.neg p) q) (both p (.neg q))

def select (test yes no : UnboundedFormula α) : UnboundedFormula α :=
  either (both test yes) (both (.neg test) no)

/-- Match the constant before the first differing bit, where the word has 0
and the constant has 1. The outer disjunction has at most one term per bit. -/
def ltTerm {n : Nat} (bits : Fin n → UnboundedFormula α) (bound : Nat) (i : Fin n) : UnboundedFormula α :=
  if binaryTranscript n bound i then
    both (.neg (bits i)) (.all fun j =>
      if j < i then (if binaryTranscript n bound j then bits j else .neg (bits j)) else .literal true)
  else .literal false

def wordLt {n : Nat} (bits : Fin n → UnboundedFormula α) (bound : Nat) : UnboundedFormula α :=
  if 2 ^ n ≤ bound then .literal true else .any (ltTerm bits bound)

/-- Subtracting one flips a bit exactly when all strictly lower bits are zero. -/
def borrow {n : Nat} (bits : Fin n → UnboundedFormula α) (i : Fin n) : UnboundedFormula α :=
  .all fun j => if i < j then .neg (bits j) else .literal true

def wordPred {n : Nat} (bits : Fin n → UnboundedFormula α) (i : Fin n) : UnboundedFormula α :=
  xor (bits i) (borrow bits i)

end UnboundedFormula

end NPOracle
