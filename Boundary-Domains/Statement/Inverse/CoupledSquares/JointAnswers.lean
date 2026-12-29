import Statement.Inverse.CoupledSquares.SquareList

/-! # The distinguished corner variables and the two-variable measurement tables -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

abbrev Family (r d : ℕ) := Context r → Question d

abbrev Generators (r d : ℕ) := Table ((Fin r × Bool) × Bool) d

def read (T : Family r d) (v : Label r) := sign (T (home v).1) (home v).2

def extract (T : Family r d) : Generators r d :=
  fun p => read T (corner p.1.1 (p.1.2,p.2))

def atCorner (X : Generators r d) (i : Fin r) (a : Answer) := X ((i,a.1),a.2)

def square (X : Generators r d) (i : Fin r) : Grid d :=
  questions 1 (atCorner X i (false,false)) (atCorner X i (true,false))
    (atCorner X i (true,true)) (atCorner X i (false,true))

def draw (X : Generators r d) : Family r d
  | .inl (i,p) => (square X i).answers p
  | .inr (p,a,b) => joint 1 (atCorner X (low p) a) (atCorner X p.1 b)

def joinRows (T : Family r d) : Table (Node r) d := fun p => T p.1 p.2

def splitRows (P : Table (Node r) d) : Family r d := fun q a => P (q,a)

def padded (R : Question d) : Table Slot d
  | .inl a => R a
  | .inr _ => 0

def Consistent (T : Family r d) (δ : ℝ) : Prop :=
  ∀ q c v, Occurs q c v → ‖read T v - sign (T q) c‖ ≤ δ

end BoundaryDomains.Coupled
