import Statement.Bounds.Sparse.Graph
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype

/-! # The finite sample space for the sparse internal graphs -/

noncomputable section
namespace BoundaryDomains.Bounds.Expanders

open Finset Equiv
open scoped Classical

variable {a b s t n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Draw (ι : Type) := Fin 10 → Perm ι

def contained (U W : Finset ι) : Finset (Perm ι) :=
  univ.filter (fun σ => U.image σ ⊆ W)

def trapped (U W : Finset ι) : Finset (Draw ι) :=
  Fintype.piFinset (fun _ => contained U W)

def failures (ι : Type) [Fintype ι] [DecidableEq ι] (b : ℕ) : Finset (Draw ι) :=
  (univ.powersetCard b).biUnion fun U =>
    (univ.powersetCard (b/10)).biUnion fun T => trapped U (U ∪ T)

def outside (π : Draw ι) (U : Finset ι) : Finset ι :=
  (univ.biUnion fun j => U.image (π j)) \ U

def links {α : Type} [Fintype α] [LinearOrder α] (π : Draw α) : Finset (α × α) :=
  ((univ : Finset (Fin 10 × α)).image (fun p =>
    (min p.2 (π p.1 p.2), max p.2 (π p.1 p.2)))).filter (fun e => e.1 < e.2)

end BoundaryDomains.Bounds.Expanders
