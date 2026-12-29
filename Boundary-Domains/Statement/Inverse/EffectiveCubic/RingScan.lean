import Statement.Inverse.Cubic.ChainGraph

/-! # Computable neighbors and short walks on a ring with added pairs -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph Cubic Finset

variable {n : ℕ}

@[instance_reducible] def ringRel (n : ℕ) : DecidableRel (ringGraph n).Adj := by
  intro x y
  change Decidable ((mark x + 1 = mark y ∨ mark y + 1 = mark x) ∨
    (edge (port n) (evenSite (Fin.last n))).Adj x y)
  letI : Decidable ((edge (port n) (evenSite (Fin.last n))).Adj x y) :=
    decidable_of_iff _ (edge_adj _ _ x y).symm
  infer_instance

@[instance_reducible] def pairRel (M : Pairs n) : DecidableRel (withPairs M).Adj := by
  intro x y
  letI := ringRel n
  rw [withPairs,sup_adj,fromRel_adj]
  infer_instance

def siteAt (n a : ℕ) : Site n :=
  if h : a/2 < n then
    if a%2 = 0 then evenSite ⟨a/2,by omega⟩ else oddSite ⟨a/2,h⟩
  else evenSite (Fin.last n)

def ringNeighbors (x : Site n) : Finset (Site n) :=
  letI := ringRel n
  filter ((ringGraph n).Adj x)
    {siteAt n (mark x + 1),siteAt n (mark x - 1),port n,evenSite (Fin.last n)}

def contacts (M : Pairs n) (x : Site n) : Finset (Site n) :=
  ringNeighbors x ∪
    (((M.filter fun e => x = left e.1).image fun e => right e.2) ∪
      ((M.filter fun e => x = right e.2).image fun e => left e.1))

def shortWalks (M : Pairs n) (x : Site n) : ℕ → Finset (Site n)
  | 0 => {x}
  | k+1 => insert x ((shortWalks M x k).biUnion (contacts M))

end BoundaryDomains.CodeGraph
