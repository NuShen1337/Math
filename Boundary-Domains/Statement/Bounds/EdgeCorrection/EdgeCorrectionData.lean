import Statement.Bounds.Spectra.MaskData
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # The edgewise matrix correction and its common normalization -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

/-- Positive contribution on the row coordinates of a rectangular block. -/
def rowRoot (B : Block ℂ m k) : Square m := CFC.sqrt (B*Bᴴ)

/-- Singular values including the right null space. -/
def singularList (B : Block ℂ m k) (i : Fin k) : ℝ :=
  Real.sqrt ((posSemidef_conjTranspose_mul_self B).isHermitian.eigenvalues i)

/-- The two oriented row roots and both signed edge blocks in common coordinates. -/
def edgeAddition (A : Square n) : Square n :=
  rowRoot A + rowRoot Aᴴ - (A + Aᴴ)

/-- Only the row contribution is summed in each orientation. -/
def rootSum (E : V → V → Prop) (e : (Σ v, Fin (r v)) ≃ Fin n) (H : Square n) :
    Square n :=
  ∑ u, ∑ v, if E u v then rowRoot (cell e u * H * cell e v) else 0

def blockAddition (E : V → V → Prop) (e : (Σ v, Fin (r v)) ≃ Fin n) (H : Square n) :
    Square n :=
  rootSum E e H - masked E e H

def normalizer (D : Square n) := (CFC.sqrt (1+D))⁻¹

def edgeNormalized (E : V → V → Prop) (e : (Σ v, Fin (r v)) ≃ Fin n) (H : Square n) :
    Square n :=
  let L := normalizer (rootSum E e H)
  L * (H + blockAddition E e H) * L

/-- The conventional edge count for symmetric loopless tests. -/
def edgeNumber (E : V → V → Prop) : ℝ := (∑ u, (degree E u:ℝ))/2

end BoundaryDomains.Bounds.Spectral
