import Statement.Inverse.ClockProgram.NewLocalData

/-! # Substitutions and conjugations in the finite list -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

def insertExpr (X : I → Expr V) : Expr I → Expr V
  | .var v => X v
  | .const q => .const q
  | .add e f => .add (insertExpr X e) (insertExpr X f)
  | .mul e f => .mul (insertExpr X e) (insertExpr X f)
  | .adj e => .adj (insertExpr X e)

def mid (e f : Expr V) : Expr V := .mul (.const (1/2)) (.add e f)

def twins (v : V) : Expr (Bool × V) := mid (.var (false,v)) (.var (true,v))

def pointer : Expr (Code V) := mid (.var dial) (.adj (.var dial))

def liftCol (q : Bool) (e : Expr (Code V)) : Expr (Code V) :=
  let a : Expr (Code V) := .var (column q false)
  let b : Expr (Code V) := .var (column q true)
  .add (.mul (.mul (.adj a) e) a) (.mul (.mul (.adj b) e) b)

def branch (i : Bool × V) : Expr (Code V) :=
  let e := Expr.var (letter i.2)
  if i.1 then liftCol true e else e

def cross (e f : Expr V) : Expr V := difference (.mul e f) (.mul f e)

def rowTerm (i j q : Bool) : Expr (Code V) :=
  .mul (.var (column q i)) (.adj (.var (column q j)))

end BoundaryDomains.Controller
