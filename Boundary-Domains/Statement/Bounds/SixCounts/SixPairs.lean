import Statement.Bounds.Geometry.Definitions

/-! # One orientation of each of the six tested pairs -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Finset Module
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {r d m : ℕ}

abbrev SixPort := ↥(off 3)

def portAt (i j : Fin 3) (h : i ≠ j) : SixPort :=
  ⟨(i,j),by simp [off,h]⟩

def sixEdges : Finset (SixPort × SixPort) :=
  univ.filter fun e =>
    (e.1.val.1 < e.1.val.2 ∧ e.2.val = e.1.val.swap) ∨
    (e.1.val.1 = e.2.val.1 ∧ e.1.val.2 < e.2.val.2)

def sixFrame (K : Type) [RCLike K] (r : ℕ) :
    Frames K (3*r) (fun _ : SixPort => r) :=
  fun u => standardFrame K r u.val.1

def readSix (Y : Frames K m (fun _ : SixPort => r)) (i j : Fin 3) : Block K m r :=
  if h : i ≠ j then Y (portAt i j h) else 0

end BoundaryDomains.Bounds.Sparse
