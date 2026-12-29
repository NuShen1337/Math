import Statement.Inverse.RectangularPins.FourLetters

/-! # Rational matrix words for the comparison equations -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

def polySub (A B : Matrix I J (Expr V)) : Matrix I J (Expr V) :=
  Matrix.of fun i j => RankRing.difference (A i j) (B i j)

def polyAdj (A : Matrix I J (Expr V)) : Matrix J I (Expr V) :=
  Matrix.of fun j i => .adj (A i j)

def polyProd [Fintype J] (A : Matrix I J (Expr V)) (B : Matrix J K (Expr V)) :
    Matrix I K (Expr V) :=
  Matrix.of fun i j => addFamily fun t => .mul (A i t) (B t j)

def polyOne (V I : Type) [DecidableEq I] : Matrix I I (Expr V) :=
  Matrix.of fun i j => .const (if i=j then 1 else 0)

def polyCopies (k : ℕ) (A : Matrix I J (Expr V)) :
    Matrix (I × Fin k) (J × Fin k) (Expr V) :=
  Matrix.of fun i j => if i.2=j.2 then A i.1 j.1 else .const 0

end BoundaryDomains.RankRing
