import Statement.Inverse.CounterCode.PrimitiveData

/-! # A universal, bounded simulation followed by unbounded search -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Nat.Partrec List.Vector

def simulate (c : Code) (x : Args (n+1)) := Code.evaln x.head c (Encodable.encode x.tail)

def running (c : Code) (x : Args (n+1)) := if (simulate c x).isSome then 0 else 1

def answer (c : Code) (x : Args (n+1)) := (simulate c x).getD 0

def extend (r : ℕ) (a : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.cases r a

def search (r : ℕ) (test result : Cmd) :=
  Cmd.seq (.seq (clear r) (.seq test (.loop (r+1) (.seq (bump r) test))))
    (.seq result (returnTo (r+1) r))

end BoundaryDomains.Counter
