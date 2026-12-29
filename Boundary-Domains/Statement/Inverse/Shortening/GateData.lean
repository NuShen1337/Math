import Statement.Inverse.Programs.ProgramData

/-! # Signed letters and short relations, Volume II, Section 14 -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

inductive Atom (V : Type) where
  | one
  | var (v : V)
  | rev (v : V)
  | neg (a : Atom V)

def Atom.rename (f : V → W) : Atom V → Atom W
  | .one => .one
  | .var v => .var (f v)
  | .rev v => .rev (f v)
  | .neg a => .neg (a.rename f)

def Atom.term : Atom V → Expr V
  | .one => .const 1
  | .var v => .var v
  | .rev v => .adj (.var v)
  | .neg a => .mul (.const (-1)) a.term

def Atom.read (a : Atom V) (X : Table V d) := eval X a.term

abbrev Duo (V : Type) := Atom V × Atom V

def liftPair (f : V → W) (p : Duo V) := (p.1.rename f,p.2.rename f)

def pairExpr (p : Duo V) := Expr.add p.1.term p.2.term

def midpoint (p : Duo V) (X : Table V d) :=
  (2:ℂ)⁻¹ • (p.1.read X + p.2.read X)

/-- Each constructor has charged length 3, 8, or 2, counting an empty word once. -/
inductive Gate (V : Type) where
  | record (z x y : Atom V)
  | mean (out left right : Duo V)
  | root (out : Duo V)

def Gate.term : Gate V → Expr V
  | .record z x y => .add z.term (.mul (.const (-1)) (.mul x.term y.term))
  | .mean p q r => .add (.mul (.const 2) (pairExpr p))
      (.mul (.const (-1)) (.add (pairExpr q) (pairExpr r)))
  | .root p => pairExpr p

def Gate.rename (f : V → W) : Gate V → Gate W
  | .record z x y => .record (z.rename f) (x.rename f) (y.rename f)
  | .mean p q r => .mean (liftPair f p) (liftPair f q) (liftPair f r)
  | .root p => .root (liftPair f p)

def defects (L : List (Gate V)) (t : ℝ) (X : Table V d) :=
  (L.map fun g => badCount (eval X g.term) t).sum

def joined (X : Table V d) (Y : Table W d) : Table (V ⊕ W) d := Sum.elim X Y

structure Network (V : Type) where
  Aux : Type
  finite : Fintype Aux
  rows : List (Gate (V ⊕ Aux))
  result : Duo (V ⊕ Aux)

attribute [instance] Network.finite

inductive Tree (V : Type) where
  | leaf (p : Duo V)
  | node (x y : Tree V)

def Tree.value (X : Table V d) : Tree V → Square d
  | .leaf p => midpoint p X
  | .node x y => (2:ℂ)⁻¹ • (x.value X + y.value X)

def Tree.count : Tree V → ℕ
  | .leaf _ => 0
  | .node x y => 1 + x.count + y.count

end BoundaryDomains.Short
