import Statement.Bounds.Sparse.WeightData

/-! # The ten two-element subsets and their disjointness weights -/

namespace BoundaryDomains.Bounds.Petersen

def pick : Fin 10 → Fin 2 → Fin 5 :=
  ![![0,1], ![0,2], ![0,3], ![0,4], ![1,2], ![1,3], ![1,4], ![2,3], ![2,4], ![3,4]]

def single (i j : Fin 10) : ℕ :=
  if i = j then 2 else if ∀ a b, pick i a ≠ pick j b then 1 else 0

def feature (i : Fin 10) (u : Fin 16) : ℤ :=
  if h : u.val < 10 then 2 * (single i ⟨u.val,h⟩ : ℤ) - 1 else 1

def optionPair : Fin 2 → Fin 10 := ![0,7]

end BoundaryDomains.Bounds.Petersen
