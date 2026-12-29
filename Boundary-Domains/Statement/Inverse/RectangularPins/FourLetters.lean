import Statement.Inverse.RectangularPins.PinData
import Statement.Inverse.Obstruction.GateOps
import Statement.Inverse.Programs.DivisionData
import Statement.Inverse.Transfer.ExpressionData

/-! # Four independent unitary letters for each source entry -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

abbrev PinKeys (I J : Type) (k l u : ℕ) :=
  (J × J) ⊕ (J × J) ⊕ (J × I) ⊕ ((J × Fin k) × Fin l) ⊕ (Fin u × (J × Fin k))

abbrev Augmented (V K : Type) := V ⊕ (K × Bool × Bool)

def fourLetters (V : Type) (q : K → ℚ) (a : K) : Expr (Augmented V K) :=
  .mul (.const (q a))
    (RankRing.difference
      (.add (.add (.var (.inr (a,false,false))) (.var (.inr (a,false,true))))
        (.var (.inr (a,true,false))))
      (.var (.inr (a,true,true))))

def assignFour (X : V → R) (A B : K → R) [Star R] : Augmented V K → R
  | .inl v => X v
  | .inr (i,false,false) => A i
  | .inr (i,false,true) => star (A i)
  | .inr (i,true,false) => B i
  | .inr (i,true,true) => star (B i)

def Pin.entries (p : Pin I J R k l u) : PinKeys I J k l u → R
  | .inl (i,j) => p.support i j
  | .inr (.inl (i,j)) => p.cut i j
  | .inr (.inr (.inl (i,j))) => p.back i j
  | .inr (.inr (.inr (.inl (i,j)))) => p.low i j
  | .inr (.inr (.inr (.inr (i,j)))) => p.high i j

def pinFrom (f : PinKeys I J k l u → R) : Pin I J R k l u :=
  ⟨Matrix.of fun i j => f (.inl (i,j)),
   Matrix.of fun i j => f (.inr (.inl (i,j))),
   Matrix.of fun i j => f (.inr (.inr (.inl (i,j)))),
   Matrix.of fun i j => f (.inr (.inr (.inr (.inl (i,j))))),
   Matrix.of fun i j => f (.inr (.inr (.inr (.inr (i,j)))))⟩

end BoundaryDomains.RankRing
