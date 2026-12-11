import Theoretical.Witness.LayerQueryModel

namespace NPOracle.OracleDiagonal.ClockedVerifier

inductive Action (C : Type) where
  | halt (accept : Bool)
  | continueAt (next : C)
  | choose (yes no : C)
  | ask (word : Word) (yes no : C)

abbrev Program (C : Type) := C → Action C
abbrev Tests := List (Word × Bool)

variable {C : Type}

/-- Bounded nondeterministic acceptance with direct membership access.
Writing a query longer than the declared address space rejects that branch. -/
def accepts (step : Program C) (O : Oracle) (space : Nat) : Nat → C → Prop
  | 0, c => step c = .halt true
  | time + 1, c =>
    match step c with
    | .halt b => b = true
    | .continueAt next => accepts step O space time next
    | .choose yes no => accepts step O space time yes ∨ accepts step O space time no
    | .ask word yes no =>
      word.length ≤ space ∧ accepts step O space time (if O word then yes else no)

/-- Enumerate accepting histories before the oracle is specified. Each ask
records the answer needed to follow that branch. -/
def traces (step : Program C) (space : Nat) : Nat → C → List Tests
  | 0, c => match step c with
    | .halt true => [[]]
    | _ => []
  | time + 1, c => match step c with
    | .halt b => if b then [[]] else []
    | .continueAt next => traces step space time next
    | .choose yes no => traces step space time yes ++ traces step space time no
    | .ask word yes no =>
      if word.length ≤ space then
        (traces step space time yes).map ((word, true) :: ·) ++
        (traces step space time no).map ((word, false) :: ·)
      else []

def agrees (O : Oracle) (tests : Tests) : Prop :=
  ∀ item ∈ tests, O item.1 = item.2

def query (step : Program C) (time space : Nat) (c : C) : LayerQuery :=
  .nondet (fun tests => tests ∈ traces step space time c ∧ tests.length ≤ time ∧
    ∀ item ∈ tests, item.1.length ≤ space) time space
    (fun _ h => h.2.1) (fun _ h => h.2.2)

end NPOracle.OracleDiagonal.ClockedVerifier
