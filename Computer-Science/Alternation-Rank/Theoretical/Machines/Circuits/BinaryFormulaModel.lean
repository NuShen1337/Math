import Theoretical.Rank.RankCircuitModel

namespace NPOracle.BoolFormula

variable {α : Type}

def select (test yes no : BoolFormula α) : BoolFormula α :=
  .disj (.conj test yes) (.conj (.neg test) no)

def agree (a b : BoolFormula α) : BoolFormula α := .neg (.xor a b)

def any (formulas : List (BoolFormula α)) : BoolFormula α :=
  formulas.foldr .disj (.literal false)

/-- Subtract one modulo the word width. Borrow advances to the remaining
high bits exactly when the least significant bit is zero. -/
def wordPred : {n : Nat} → (Fin n → BoolFormula α) → Fin n → BoolFormula α
  | 0, _, i => i.elim0
  | n + 1, bits, i =>
    Fin.lastCases (.neg (bits (Fin.last n)))
      (fun j => select (bits (Fin.last n)) (bits j.castSucc) (wordPred (fun k => bits k.castSucc) j)) i

/-- A big-endian binary word is smaller than a constant. Only a single
recursive branch is needed after comparing the most significant bit. -/
def wordLt : {n : Nat} → (Fin n → BoolFormula α) → Nat → BoolFormula α
  | 0, _, bound => .literal (decide (0 < bound))
  | n + 1, bits, bound =>
    if 2 ^ (n + 1) ≤ bound then .literal true
    else if bound ≤ 2 ^ n then
      .conj (.neg (bits 0)) (wordLt (fun i => bits i.succ) bound)
    else .disj (.neg (bits 0)) (wordLt (fun i => bits i.succ) (bound - 2 ^ n))

def wordAll {n : Nat} (bits : Fin n → BoolFormula α) (value : Bool) : BoolFormula α :=
  all ((List.finRange n).map fun i => if value then bits i else .neg (bits i))

/-- Test ordinary successor, rejecting overflow. The high bits must agree
unless the tail is all ones and the next tail is all zeros. -/
def wordSuccessor : {n : Nat} → (Fin n → BoolFormula α) → (Fin n → BoolFormula α) → BoolFormula α
  | 0, _, _ => .literal false
  | _ + 1, before, after =>
    let tailBefore i := before i.succ
    let tailAfter i := after i.succ
    .disj
      (.conj (.neg (.xor (before 0) (after 0))) (wordSuccessor tailBefore tailAfter))
      (.conj (.conj (.neg (before 0)) (after 0))
        (.conj (wordAll tailBefore true) (wordAll tailAfter false)))

end NPOracle.BoolFormula
