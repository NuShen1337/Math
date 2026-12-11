import Paper.EmptyIndependentModel
import Mathlib.Data.Fintype.Pi

namespace NPOracle.KrentelLayers

variable {k n : Nat}

abbrev width (k n : Nat) := k * ((n+1)*2)
abbrev Tests (k n : Nat) := Fin k → Transcript n → Bool

def wire (i : Fin k) (p : Fin (n+1)) (b : Fin 2) : Fin (width k n) :=
  finProdFinEquiv (i,finProdFinEquiv (p,b))

def read (x : Transcript (width k n)) (i : Fin k) : Transcript n :=
  fun j => x (wire i j.succ 0)

/-- The first pair is (enter,exit). Later pairs encode a bit and its complement. -/
def activeRow (y : Transcript n) (t : Fin ((n+1)*2)) : Bool :=
  let p := finProdFinEquiv.symm t
  let v := (Fin.cons true y : Transcript (n+1)) p.1
  if p.2 = 0 then v else !v

def opening (i : Fin k) (y : Transcript n) : Transcript (width k n) := fun t =>
  let p := finProdFinEquiv.symm t
  if p.1 = i then activeRow y p.2 else decide (p.1 < i)

def closing (n : Nat) (i : Fin k) : Transcript (width k n) := fun t =>
  decide ((finProdFinEquiv.symm t).1 ≤ i)

/-- Recover the candidate from its positive rails and check the entire
pattern, so that evaluating a point never searches over witnesses. -/
def output (V : Tests k n) (x : Transcript (width k n)) : Bool :=
  decide (∃ i, x = opening i (read x i) ∧ V i (read x i) = true)

def sat (V : Tests k n) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ∃ y, V i y = true)

end NPOracle.KrentelLayers
