import Statement.Foundations.FiniteTest.MatrixSyntax
import Statement.Foundations.EffectiveGraphs.GraphEdge

/-! # One rational polynomial for a finite graph, order or cap -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def vertexTest (real : Bool) (d a : ℕ) : Term :=
  let P := input a
  (entries d (adj P) P).plus ((entries d (times d P P) P).plus
    (if real then imag d P else .const 0))

def edgesTest (T : Graph) (d : ℕ) (z : ℚ) (a b : ℕ) : Term :=
  if T.edge a b then normTest d z (times d (input a) (input b)) (gram a b) else .const 0

def slack : Term := .coord (0,0,0,0,0,0)

def traces (n d : ℕ) : Term :=
  .total n fun a => .total d fun i => (input a i i).1

def totalTest (n d : ℕ) (t : ℚ) : Term :=
  (traces n d).gap ((Term.total d (fun _ => .const t)).plus slack.sq)

def formula (real : Bool) (T : Graph) (d : ℕ) (z t : ℚ) : Term :=
  (totalTest T.n d t).plus
    ((Term.total T.n (vertexTest real d)).plus
      (Term.total T.n fun a => Term.total T.n (edgesTest T d z a)))

def capsFormula (real : Bool) (T : Graph) (k : ℕ) (z t : ℚ) : Term :=
  .any k fun i => formula real T (i+1) z t

def field (real : Bool) : Coeff := if real then .real else .complex

def decoded (x : Assignment) (T : Graph) (d : ℕ) : Table (Fin T.n) d :=
  fun a => mat x d (input a.val)

end BoundaryDomains.FiniteTest
