import Statement.Bounds.Volume.MetricPath
import Statement.Bounds.Spectra.MaskData

/-! # The spectral projection above a fixed height and its logarithmic coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Unitary
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}

def pick (p : ℝ) (vals : Fin d → ℝ) (i : Fin d) : ℂ := if p < vals i then 1 else 0

def spectral (h : H.PosDef) (p : ℝ) :=
  conjStarAlgAut ℂ (Square d) h.isHermitian.eigenvectorUnitary
    (Matrix.diagonal (pick p h.isHermitian.eigenvalues))

def logList (h : H.PosDef) (i : Fin d) := Real.log (h.isHermitian.eigenvalues i)

def height (h : H.PosDef) (w : ℝ) : ℕ := above h.posSemidef (Real.exp w)

end BoundaryDomains.Bounds.Flow
