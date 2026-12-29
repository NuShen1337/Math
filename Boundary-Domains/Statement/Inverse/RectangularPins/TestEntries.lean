import Statement.Inverse.RectangularPins.WitnessMatrix

/-! # The five matrix residuals as one finite family of scalar equations -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

abbrev TestKeys (I J : Type) (k l : ℕ) :=
  (J × J) ⊕ (I × J) ⊕ (Fin l × Fin l) ⊕ ((J × Fin k) × Fin l) ⊕
    ((J × Fin k) × (J × Fin k))

def pinRows (A : Matrix J J R) (B : Matrix I J R)
    (C : Matrix (Fin l) (Fin l) R) (D : Matrix (J × Fin k) (Fin l) R)
    (E : Matrix (J × Fin k) (J × Fin k) R) : TestKeys I J k l → R
  | .inl (i,j) => A i j
  | .inr (.inl (i,j)) => B i j
  | .inr (.inr (.inl (i,j))) => C i j
  | .inr (.inr (.inr (.inl (i,j)))) => D i j
  | .inr (.inr (.inr (.inr (i,j)))) => E i j

variable [Fintype I] [Fintype J]

def Pin.checks (p : Pin I J (Expr V) k l u) (Z : Matrix I J (Expr V)) :
    TestKeys I J k l → Expr V :=
  pinRows (polySub p.cut (polyProd p.back Z)) (polySub Z (polyProd Z p.support))
    (polySub (polyOne V (Fin l)) (polyProd (polyAdj p.low) p.low))
    (polySub p.low (polyProd (polyCopies k p.cut) p.low))
    (polySub (polyCopies k p.support) (polyProd (polyAdj p.high) p.high))

def Pin.residuals [Ring R] [StarRing R] (p : Pin I J R k l u) (Z : Matrix I J R) :
    TestKeys I J k l → R :=
  pinRows (p.cut-p.back*Z) (Z-Z*p.support)
    (1-p.lowᴴ*p.low) (p.low-copies k p.cut * p.low) (copies k p.support-p.highᴴ*p.high)

end BoundaryDomains.RankRing
