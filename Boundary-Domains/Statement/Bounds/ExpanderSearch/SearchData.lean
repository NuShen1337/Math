import Statement.Bounds.Sparse.Graph

/-! # Finite enumeration of simple oriented graphs -/

namespace BoundaryDomains.Bounds.Expanders

open Finset

variable {a : ℕ}

def bit (U : Finset (Fin a)) (i : Fin a) : ℕ := if i ∈ U then 1 else 0

def exits (U : Finset (Fin a)) (e : Fin a × Fin a) : ℕ :=
  if e.1 ∈ U then if e.2 ∈ U then 0 else 1 else if e.2 ∈ U then 1 else 0

def checkEdges (T : Finset (Fin a × Fin a)) : Bool :=
  decide ((∀ e ∈ T, e.1 < e.2) ∧
    (∀ i : Fin a, (∑ e ∈ T, (bit {e.1} i + bit {e.2} i)) ≤ 20) ∧
    (∀ U ∈ (univ : Finset (Fin a)).powerset, 2*U.card ≤ a →
      U.card ≤ 10 * ∑ e ∈ T, exits U e))

def possibleEdges (a : ℕ) : List (Fin a × Fin a) :=
  ((List.finRange a).flatMap fun i => (List.finRange a).map fun j => (i,j)).filter
    (fun e => decide (e.1 < e.2))

def candidates (a : ℕ) : List (Finset (Fin a × Fin a)) :=
  (possibleEdges a).sublists.map List.toFinset

def searchEdges (a : ℕ) : Finset (Fin a × Fin a) :=
  ((candidates a).find? checkEdges).getD ∅

end BoundaryDomains.Bounds.Expanders
