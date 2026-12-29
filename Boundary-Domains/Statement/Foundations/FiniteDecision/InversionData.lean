import Statement.Foundations.FiniteDecision.InvPresentation
import Statement.Foundations.FiniteTest.FormulaTests
import Statement.Foundations.FiniteTest.TableTests

/-! # Numbered bounded inversion instances and literal graph inputs -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

structure Inversion where
  vars : ℕ
  count : ℕ
  clause : Fin count → Clause (Fin vars)

def unitCode (n : ℕ) : List Bool := List.replicate n true ++ [false]

def fieldCode (s : List Bool) := unitCode s.length ++ s

def clauseCode : Clause (Fin n) → List Bool
  | .one i => [false,false] ++ unitCode i.val
  | .plus i j k => [false,true] ++ unitCode i.val ++ unitCode j.val ++ unitCode k.val
  | .inv i j => [true,false] ++ unitCode i.val ++ unitCode j.val

def inversionCode (p : Inversion) : List Bool :=
  unitCode p.vars ++ unitCode p.count ++ (List.ofFn p.clause).flatMap clauseCode

def graphCode (T : Graph) : List Bool :=
  unitCode T.n ++ (List.ofFn fun i => List.ofFn fun j => decide (T.G.Adj i j)).flatten

def yesInversion (p : Inversion) : Prop := Solvable p.clause

def reachesRatio (real : Bool) (T : Graph) : Prop :=
  T.n / (11 : ℝ) ≤ optimum (field real) T.G.Adj (if real then 22 else 11) 0

end BoundaryDomains.FiniteTest
