import Statement.Foundations.FiniteTest.RealSyntax

/-! # Splitting complex variables and matrix polynomials into real coordinates -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

abbrev Parts := Term × Term
abbrev ArrayExpr := ℕ → ℕ → Parts

def join (a : Parts) (x : Assignment) : ℂ := ⟨a.1.evaluate x,a.2.evaluate x⟩

def prod (a b : Parts) : Parts :=
  ((a.1.times b.1).plus (a.2.times b.2).neg,
   (a.1.times b.2).plus (a.2.times b.1))

def sum (a b : Parts) : Parts := (a.1.plus b.1,a.2.plus b.2)

def conj (a : Parts) : Parts := (a.1,a.2.neg)

def csum (d : ℕ) (f : ℕ → Parts) : Parts :=
  (.total d (fun i => (f i).1),.total d (fun i => (f i).2))

def coords (k a b : ℕ) : ArrayExpr := fun i j =>
  (.coord (k,a,b,i,j,0), .coord (k,a,b,i,j,1))

def input (a : ℕ) := coords 1 a 0

def gram (a b : ℕ) := coords 2 a b

def mat (x : Assignment) (d : ℕ) (A : ArrayExpr) : Square d :=
  Matrix.of fun i j => join (A i.val j.val) x

def plus (A B : ArrayExpr) : ArrayExpr := fun i j => sum (A i j) (B i j)

def adj (A : ArrayExpr) : ArrayExpr := fun i j => conj (A j i)

def times (d : ℕ) (A B : ArrayExpr) : ArrayExpr := fun i j =>
  csum d (fun r => prod (A i r) (B r j))

def target (z : ℚ) : ArrayExpr := fun i j =>
  if i = j then ((Term.const z).sq,.const 0) else (.const 0,.const 0)

def entries (d : ℕ) (A B : ArrayExpr) : Term :=
  .total d fun i => .total d fun j =>
    ((A i j).1.gap (B i j).1).plus ((A i j).2.gap (B i j).2)

def imag (d : ℕ) (A : ArrayExpr) : Term :=
  .total d fun i => .total d fun j => (A i j).2.sq

def normTest (d : ℕ) (z : ℚ) (A L : ArrayExpr) : Term :=
  entries d (plus (times d (adj A) A) (times d (adj L) L)) (target z)

end BoundaryDomains.FiniteTest
