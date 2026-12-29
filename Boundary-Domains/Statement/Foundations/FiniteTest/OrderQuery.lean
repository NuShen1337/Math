import Statement.Foundations.Oracle.OracleGraph
import Statement.Foundations.Experiments.Definitions

/-! # An explicitly supplied order, window and threshold -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

abbrev Order := Graph × ℕ × ℚ
abbrev Query := Graph × ℕ × ℚ × ℚ

def query (p : Query) : Prop :=
  0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ (p.2.2.2 : ℝ) ≤ p.1.S p.2.1 p.2.2.1

def peak (p : Order) :=
  if 0 < p.2.1 ∧ 0 ≤ p.2.2 then peakRank .complex p.1.G.Adj p.2.2 p.2.1 else 0

def value (p : Order) : ℚ := (peak p : ℚ) / p.2.1

def running (T : Graph) (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => max (running T z k) (value (T,k+1,z))

def cap (p : Order) := running p.1 p.2.2 p.2.1

def atRank (p : Order × ℕ) : Query :=
  (p.1.1, p.1.2.1, p.1.2.2, (p.2:ℚ) / p.1.2.1)

end BoundaryDomains.FiniteTest
