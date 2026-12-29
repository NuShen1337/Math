import Statement.Inverse.GraphMinimum.PairedSlots

/-! # Polynomial tests for both edge systems and a common rank reward -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

def letter (side : Bool) (v : I) : Expr (I × Bool) :=
  if side then .mul (.mul (.var (v,true)) (.var (v,false))) (.adj (.var (v,true)))
  else .var (v,false)

def deficit (side : Bool) (v : I) : Expr (I × Bool) :=
  .mul (.const (1/2)) ((Expr.const 1).minus (letter side v))

def multiplier (side : Bool) (v : I) : Expr (I × Bool) :=
  (Expr.const 1).minus (.mul (deficit side v) (deficit side v))

def twoEdges (E : I → I → Prop) (side : Bool) (p : I × I) : Expr (I × Bool) :=
  if E p.2 p.1 then .mul (multiplier side p.2) (multiplier side p.1) else .const 0

end BoundaryDomains.Minimum
