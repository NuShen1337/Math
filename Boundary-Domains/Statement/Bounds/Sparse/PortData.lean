import Statement.Bounds.Sparse.Graph
import Statement.Bounds.Sparse.SimplexData

/-! # The matching and the two types of edges between distinct ports -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Simplex Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {k p d m r : ℕ} {K : Type} [RCLike K] {Φ γ ε : ℝ}
  {T : Fin k → Finset (Fin k × Fin k)} {a b : Fin k × Fin k}

def adjacents (S : Finset (Fin k × Fin k)) (j : Fin k) : Finset (Fin k) :=
  (S.filter (fun e => e.1 = j)).image Prod.snd ∪
    (S.filter (fun e => e.2 = j)).image Prod.fst

def neighbors (T : Fin k → Finset (Fin k × Fin k)) (a : Fin k × Fin k) :
    Finset (Fin k × Fin k) :=
  insert a.swap ((adjacents (T a.1) a.2).image (fun j => (a.1,j)))

def metricLabels (k p : ℕ) := off k ×ˢ (univ : Finset (Labels p))

def hardGroup (a : Fin k × Fin k) (p : ℕ) :=
  ({a,a.swap} : Finset (Fin k × Fin k)) ×ˢ (univ : Finset (Labels p))

def metricLinks (T : Fin k → Finset (Fin k × Fin k))
    (a : Fin k × Fin k) (i : Labels p) :=
  ((insert a (neighbors T a)) ×ˢ (univ : Finset (Labels p))).erase (a,i)

end BoundaryDomains.Bounds.Sparse
