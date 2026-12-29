import Statement.Foundations.Reader.ReaderData

/-! # Joint spectral projections and the six questions -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

structure Symmetry (K A : Square d) : Prop where
  carrier : IsProjection K
  hermitian : Aᴴ = A
  left : K*A = A
  right : A*K = A
  square : A*A = K

def spectral (K A : Square d) (s : Bool) :=
  (2:ℂ)⁻¹ • (K + flip s A)

def joint (K A B : Square d) : Question d :=
  fun i => spectral K A i.1 * spectral K B i.2

def questions (K A B D E : Square d) : Grid d where
  r₁ := joint K A B
  r₂ := joint K D E
  r₃ := joint K (A*D) (B*E)
  c₁ := joint K A D
  c₂ := joint K B E
  c₃ := joint K (A*B) (D*E)

def shift (Z : Answer → Block ℂ d m) (p : Answer → Answer) : Square d :=
  total fun i => Z (p i) * (Z i)ᴴ

def secondFlip (i : Answer) : Answer := (i.1,!i.2)

def firstFlip (i : Answer) : Answer := (!i.1,i.2)

structure Bases (R : Question d) (Z : Answer → Block ℂ d m) : Prop where
  iso : ∀ i, (Z i)ᴴ * Z i = 1
  span : ∀ i, Z i * (Z i)ᴴ = R i

end BoundaryDomains.Reader
