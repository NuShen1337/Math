import Statement.Inverse.Construction.ClockIndex
import Statement.Inverse.Shared.MatchData

/-! # The seven-unitary clock as four rational polynomial tests -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

abbrev Controls := Fin 7
abbrev Sides := Bool × Bool
abbrev Input (d : ℕ) := Table Controls d

def stepRat (p : ℕ) : ℚ := 1/(32*p)

def current (p q : ℕ) : Expr Controls :=
  let R := defectExpr (.var 0 : Expr Controls)
  let H := defectExpr (.var 1 : Expr Controls)
  .add (.mul (.const (1-stepRat p)) (power R q))
    (.mul (.const (stepRat p)) (.mul (.mul (power R p) H) (power R p)))

def following (p q : ℕ) : Expr Controls :=
  difference (current p q) (.mul (.const (2*stepRat p)) (power (defectExpr (.var 0)) p))

def sumPart (U : Square d) := (1/2:ℂ) • (U+Uᴴ)
def diffPart (U : Square d) := (1/2:ℂ) • (U-Uᴴ)

def coinTerm (b : Bool) : Expr Controls :=
  let e : Expr Controls := .var 6
  .mul (.const (1/2)) (if b then difference e (.adj e) else .add e (.adj e))

def entryTerm (i j : Bool) : Expr Controls :=
  .mul (.mul (.var (if i then 3 else 2)) (coinTerm (i != j))) (.var (if j then 5 else 4))

def component (p q : ℕ) (i j k : Bool) : Expr Controls :=
  .mul (.mul (entryTerm i k) (current p q)) (.adj (entryTerm j k))

def neutral (p q : ℕ) (s : Sides) : Expr Controls :=
  difference (.add (component p q s.1 s.2 false) (component p q s.1 s.2 true))
    (if s.1 = s.2 then (if s.1 then following p q else .const 1) else .const 0)

def quad (A B C D : Square d) : Square (d+d) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D)

def turn (U : Square d) := quad (sumPart U) (diffPart U) (diffPart U) (sumPart U)

def rotation (X : Input d) : Square (d+d) :=
  diagonalPair (X 2,X 3) * turn (X 6) * diagonalPair (X 4,X 5)

def tests (X : Input d) (p q : ℕ) : Square (d+d) :=
  let f := fun i j => eval X (neutral p q (i,j))
  quad (f false false) (f false true) (f true false) (f true true)

def exponent (p q : ℕ) : ℝ := 1-((p:ℝ)/q)⁻¹

end BoundaryDomains.Clock
