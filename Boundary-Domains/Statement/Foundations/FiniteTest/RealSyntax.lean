import Statement.Foundations.FiniteTest.OrderQuery
import Mathlib.RingTheory.Algebraic.Basic

/-! # Real polynomials with typed matrix-coordinate labels -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

/-- Kind, two vertex numbers, row, column and component. -/
abbrev Key := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

inductive Term where
  | coord (i : Key)
  | const (q : ℚ)
  | plus (a b : Term)
  | times (a b : Term)

abbrev Assignment := Key → ℝ

def Term.evaluate (x : Assignment) : Term → ℝ
  | .coord i => x i
  | .const q => q
  | .plus a b => a.evaluate x + b.evaluate x
  | .times a b => a.evaluate x * b.evaluate x

def Term.size : Term → ℕ
  | .coord _ | .const _ => 1
  | .plus a b | .times a b => a.size + b.size + 1

def Term.total : ℕ → (ℕ → Term) → Term
  | 0,_ => .const 0
  | n+1,f => .plus (Term.total n f) (f n)

def Term.any : ℕ → (ℕ → Term) → Term
  | 0,_ => .const 1
  | n+1,f => .times (Term.any n f) (f n)

def Term.neg (a : Term) := Term.times (.const (-1)) a

def Term.sq (a : Term) := Term.times a a

def Term.gap (a b : Term) := (a.plus b.neg).sq

def ZeroExists (f : Term) : Prop := ∃ x : Assignment, f.evaluate x = 0

/-- Sampling for an arbitrary rational polynomial, including reducible ones. -/
def RealSampling : Prop :=
  ∀ f : Term, ZeroExists f →
    ∃ x : Assignment, (∀ i, IsAlgebraic ℚ (x i)) ∧ f.evaluate x = 0

end BoundaryDomains.FiniteTest
