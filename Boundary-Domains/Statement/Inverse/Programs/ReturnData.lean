import Statement.Inverse.Programs.ProgramData

/-! # A polynomial list with one test per vertex and one per directed edge -/

noncomputable section
namespace BoundaryDomains.Program

open scoped Classical
variable {V W : Type*} {d : ℕ} {F : Coeff} {z K Q ρ : ℝ}

def Expr.minus (f g : Expr V) : Expr V := .add f (.mul (.const (-1)) g)

def vertexTest (v : V) : Expr V :=
  .mul (.const (1/2)) ((Expr.const 1).minus (.var v))

def edgeFactor (v : V) : Expr V :=
  (Expr.const 1).minus (.mul (vertexTest v) (vertexTest v))

/-- The product is indexed by the right vertex first, as in the rank charge
at each target. In an undirected graph E can be any chosen orientation. -/
abbrev TestIndex (E : V → V → Prop) := V ⊕ {e : V × V // E e.2 e.1}

def returnList (E : V → V → Prop) : TestIndex E → Expr V
  | .inl v => vertexTest v
  | .inr e => .mul (edgeFactor e.val.2) (edgeFactor e.val.1)

end BoundaryDomains.Program
