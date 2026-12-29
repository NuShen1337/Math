import Statement.Inverse.Programs.DivisionData

/-! # Block columns and a prefix of two free unitaries -/

noncomputable section
namespace BoundaryDomains.Column

open Matrix Program
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {b d : ℕ} {Y : Table (Fin b) d} {P Q : Square d}

def flat (Y : Table (Fin b) d) : Block ℂ (b*d) d :=
  Matrix.of fun i j => Y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 j

def blocks (X : Block ℂ (b*d) d) : Table (Fin b) d :=
  fun i => Matrix.of fun r j => X (finProdFinEquiv (i,r)) j

def inclusion (i : Fin b) : Table (Fin b) d := fun j => if j = i then 1 else 0

def halfSum (P Q : Square d) := (1/2 : ℂ) • (P+Q)

def halfDiff (P Q : Square d) := (1/2 : ℂ) • (P-Q)

def first (V : Type) : Expr (Bool ⊕ V) :=
  .mul (.const (1/2)) (.add (.var (.inl false)) (.var (.inl true)))

def rest (V : Type) : Expr (Bool ⊕ V) :=
  .mul (.const (1/2)) (difference (.var (.inl false)) (.var (.inl true)))

def extend (p : Fin b → Expr V) : Fin (b+1) → Expr (Bool ⊕ V) :=
  Fin.cases (first V) (fun i => .mul (rename Sum.inr (p i)) (rest V))

end BoundaryDomains.Column
