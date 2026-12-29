import Mathlib.Combinatorics.SimpleGraph.Girth

/-! # Finite neighborhoods used to choose the new matching edges -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

def near [Fintype V] (G : SimpleGraph V) (x : V) (r : ℕ) :=
  univ.filter (fun y => ∃ p : G.Walk x y, p.length ≤ r)

def portSize (r : ℕ) := 2*4^(r+1)+r+2

end BoundaryDomains.Cubic
