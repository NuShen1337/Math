import Statement.Inverse.Programs.DivisionData
import Statement.Inverse.Programs.RoundData

/-! # A common algebraic price specified by a rational interval -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

/-- With real coefficients the same expression can be evaluated on all four fields. -/
def defect (A : Square d) : Square d := (1/4:ℂ) • ((2:ℂ) • (1 : Square d) - A - Aᴴ)

def defectExpr (e : Expr V) : Expr V :=
  .mul (.const (1/4)) (difference (difference (.const 2) e) (.adj e))

def listSum (L : List (Expr V)) : Expr V := L.foldr Expr.add (.const 0)

def plug (g : Polynomial ℚ) (e : Expr V) : Expr V :=
  listSum (g.support.toList.map fun i => .mul (.const (g.coeff i)) (power e i))

structure IntervalTest where
  lo : ℚ
  hi : ℚ
  poly : Polynomial ℚ

/-- A sign test on a closed interval. The polynomial is scaled to fit a contraction. -/
structure Isolates (a : IntervalTest) (x : ℝ) : Prop where
  left : 0 < a.lo
  right : a.hi ≤ 4
  inside : (a.lo : ℝ) < x ∧ x < a.hi
  neg : ∀ z : ℝ, a.lo ≤ z → z < x → Polynomial.aeval z a.poly < 0
  pos : ∀ z : ℝ, x ≤ z → z ≤ a.hi → Polynomial.aeval z a.poly ∈ Set.Icc (0:ℝ) 1

abbrev SharedVar := Fin 5 ⊕ Bool
abbrev SharedRow := Fin 5 ⊕ Fin 5 ⊕ Fin 5

def siteTest (i : Fin 5) : Expr SharedVar := defectExpr (.var (.inl i))

def centralTest (a : IntervalTest) : Expr SharedVar :=
  .add (.const a.lo) (.mul (.const (a.hi - a.lo)) (defectExpr (.var (.inr false))))

def shared (a : IntervalTest) : SharedRow → Expr SharedVar
  | .inl i => siteTest i
  | .inr (.inl _) => difference (plug a.poly (centralTest a)) (defectExpr (.var (.inr true)))
  | .inr (.inr _) => difference (listSum (univ.toList.map siteTest)) (centralTest a)

def withUnits (L : J → Expr V) (k : ℕ) : J ⊕ Fin k → Expr V :=
  Sum.elim L (fun _ => .const 1)

end BoundaryDomains.Program
