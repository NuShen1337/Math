import Statement.Inverse.EffectiveCubic.RingScan

/-! # Finite search for an unused site and one matching exchange -/

namespace BoundaryDomains.CodeGraph

open Cubic Finset

variable {n : ℕ}

def firstFin (hn : 0 < n) (p : Fin n → Prop) [DecidablePred p] : Fin n :=
  ((List.finRange n).find? fun i => decide (p i)).getD ⟨0,hn⟩

def extendAt (hn : 0 < n) (M : Pairs n) (i u v : Fin n) : Pairs n :=
  if i ∈ M.image Prod.fst then
    let j := firstFin hn fun j => (i,j) ∈ M
    insert (u,j) (insert (i,v) (M.erase (i,j)))
  else insert (i,v) M

def nextPairs (r : ℕ) (hn : 0 < n) (M : Pairs n) : Pairs n :=
  let X := M.image Prod.fst
  let Y := M.image Prod.snd
  let u := firstFin hn (· ∉ X)
  let v := firstFin hn (· ∉ Y)
  let a := shortWalks M (left u) (r+1)
  let b := shortWalks M (right v) (r+1)
  let i := firstFin hn fun i => left i ∉ a ∧ left i ∉ b
  extendAt hn M i u v

def pairsAfter (r : ℕ) (hn : 0 < n) : ℕ → Pairs n
  | 0 => ∅
  | k+1 => nextPairs r hn (pairsAfter r hn k)

def fullPairs (r : ℕ) : Pairs (portSize r) :=
  pairsAfter r (by unfold portSize; omega) (portSize r)

end BoundaryDomains.CodeGraph
