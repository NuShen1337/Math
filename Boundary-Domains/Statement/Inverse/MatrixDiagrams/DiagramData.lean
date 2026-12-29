import Statement.Inverse.Obstruction.GateOps

/-! # Ring laws expressed in pairs of unitaries for each bounded element -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

abbrev Laws (R : Type) := Unit ⊕ (R × R) ⊕ (R × R) ⊕ R

def nameValue (b : R → ℕ) (r : R) : Expr (R × Bool) :=
  .mul (.const (b r)) (midpoint (.var (r,false)) (.var (r,true)))

def relations [Ring R] [StarRing R] (b : R → ℕ) : Laws R → Expr (R × Bool)
  | .inl _ => difference (nameValue b 1) (.const 1)
  | .inr (.inl (r,s)) => difference (nameValue b (r+s)) (.add (nameValue b r) (nameValue b s))
  | .inr (.inr (.inl (r,s))) => difference (nameValue b (r*s)) (.mul (nameValue b r) (nameValue b s))
  | .inr (.inr (.inr r)) => difference (nameValue b (star r)) (.adj (nameValue b r))

end BoundaryDomains.RankRing
