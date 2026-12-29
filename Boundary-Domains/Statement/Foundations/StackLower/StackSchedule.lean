import Statement.Foundations.LoopMachine.StackCost
import Mathlib.Computability.TuringMachine.Computable

/-! # Finite control locations and bounds on stack indices -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

deriving instance DecidableEq for Command

def Command.largest : Command → ℕ
  | .pass => 0
  | .push i _ | .pop i => i
  | .read i j => max i j
  | .seq p q => max p.largest q.largest
  | .branch i _ p q => max i (max p.largest q.largest)
  | .loop i p => max i p.largest

/-- The rest of the program is part of each location. A loop returns to its
own location, so its body needs to be listed only once. -/
def Command.sites : Command → List Command → Finset (List Command)
  | .pass, w => {.pass :: w}
  | .push i b, w => {.push i b :: w}
  | .pop i, w => {.pop i :: w}
  | .read i j, w => {.read i j :: w}
  | .seq p q, w => insert (.seq p q :: w) (p.sites (q :: w) ∪ q.sites w)
  | .branch i a p q, w => insert (.branch i a p q :: w) (p.sites w ∪ q.sites w)
  | .loop i p, w => insert (.loop i p :: w) (p.sites (.loop i p :: w))

structure Layout where
  last : ℕ
  places : Finset (List Command)

def Command.layout (p : Command) : Layout := ⟨p.largest,p.sites []⟩

abbrev Layout.Id (L : Layout) := Fin (L.last + 2)

abbrev Layout.Label (L : Layout) := ↥(insert ([] : List Command) L.places)

def Layout.reg (L : Layout) (i : ℕ) : L.Id :=
  ⟨i % (L.last + 2),Nat.mod_lt _ (by omega)⟩

def Layout.label (L : Layout) (w : List Command) : L.Label :=
  if h : w ∈ L.places then ⟨w,mem_insert_of_mem h⟩ else ⟨[],mem_insert_self _ _⟩

end BoundaryDomains.Bounded.Stack
