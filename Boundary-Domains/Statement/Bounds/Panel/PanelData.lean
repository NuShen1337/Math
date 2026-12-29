import Statement.Foundations.Reader.ReaderGraph
import Statement.Foundations.Coefficients.EntriesData
import Statement.Foundations.Reader.CliqueData

/-! # A reader with two prescribed axes and an optional test port -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

def src : Vertex := .inl (.r₁,false,false)

def dst : Vertex := .inl (.r₁,true,false)

def out (σ : Bool) : Vertex := .inl (.c₂,false,σ)

structure Linked (F : Coeff) (P Q : Square d) (W : Table Vertex d) : Prop where
  fits : Fits F Reader.edge 0 W
  full : ∀ p, totalRank (W ∘ Reader.block p) = d
  left : W src = P
  right : W dst = Q

def filler (H : Table Answer d) : Table Reader.Slot d :=
  Sum.elim H (fun i => if i = 0 then 1 - ∑ a, H a else 0)

def front (A B C D : Block ℂ d s) : Answer → Block ℂ d s
  | (false,false) => A
  | (true,false) => B
  | (false,true) => C
  | (true,true) => D

def plane (A : Block ℂ d s) := A * Aᴴ

end BoundaryDomains.Bounds.Panels
