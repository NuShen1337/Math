import Statement.Foundations.Scales.ScaleData
import Statement.Bounds.Spectra.MaskData

/-! # An ambient inclusion and a scaled vertical pair of frames -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

def inc (d n : ℕ) := padRows n (1 : Square d)

def extend (n : ℕ) (Q : Square d) : Square (d+n) :=
  inc d n * Q * (inc d n)ᴴ

def bottom (d : ℕ) (C : Block ℂ n k) : Block ℂ (d+n) k :=
  Matrix.of fun i j => Fin.addCases (fun _ => 0) (fun a => C a j) i

def cover (x : ℝ) (A : Block ℂ d k) (C : Block ℂ n k) : Block ℂ (d+n) k :=
  (Real.sqrt (1+x))⁻¹ • (padRows n A + bottom d C)

end BoundaryDomains.Bounds.Flow
