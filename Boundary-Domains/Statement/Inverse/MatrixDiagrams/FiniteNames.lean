import Statement.Inverse.Transfer.UniversalData
import Statement.Inverse.Programs.DivisionData

/-! # The finite set of unitary symbols in an expression -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def symbols : Expr I → Finset I
  | .var i => {i}
  | .const _ => ∅
  | .add f g => symbols f ∪ symbols g
  | .mul f g => symbols f ∪ symbols g
  | .adj f => symbols f

def symbolsOf [Fintype J] (L : J → Expr I) (i : I) :=
  insert i (univ.biUnion (fun j => symbols (L j)))

def compressNames (s : Finset I) (i : ↥s) (v : I) : ↥s :=
  if h : v ∈ s then ⟨v,h⟩ else i

end BoundaryDomains.RankRing
