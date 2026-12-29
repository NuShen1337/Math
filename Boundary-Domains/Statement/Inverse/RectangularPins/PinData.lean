import Statement.Inverse.Comparison.SupportCutData

/-! # Support and comparison witnesses for a rectangular expression -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

/-- The cut comes from a bounded left multiple of the rectangular input.
The two comparison maps have the zero rows and columns removed. -/
structure Pin (I J R : Type) (k l u : ℕ) where
  support : Matrix J J R
  cut : Matrix J J R
  back : Matrix J I R
  low : Matrix (J × Fin k) (Fin l) R
  high : Matrix (Fin u) (J × Fin k) R

def Pin.map (p : Pin I J R k l u) (f : R → V) : Pin I J V k l u :=
  ⟨p.support.map f,p.cut.map f,p.back.map f,p.low.map f,p.high.map f⟩

variable [Fintype I] [Fintype J]

def Pin.lowerLoss (p : Pin I J (Square d) k l u) (Z : Grid I J d) : ℕ :=
  entryCost (p.cut - p.back*Z)

def Pin.upperLoss (p : Pin I J (Square d) k l u) (Z : Grid I J d) : ℕ :=
  entryCost (Z - Z*p.support)

def Pin.lowCost (p : Pin I J (Square d) k l u) : ℕ :=
  entryCost (1 - p.lowᴴ*p.low) + entryCost (p.low - copies k p.cut * p.low)

def Pin.highCost (p : Pin I J (Square d) k l u) : ℕ :=
  entryCost (copies k p.support - p.highᴴ*p.high)

end BoundaryDomains.RankRing
