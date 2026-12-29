import Statement.Bounds.Geometry.TestData
import Statement.Bounds.Spectra.LogMatrix
import Statement.Inverse.Programs.FactorData

/-! # The block Gram model for the four coefficient fields -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

/-- The columns, including empty blocks, are numbered by a single equivalence. -/
structure Gram (F : Coeff) (E : V → V → Prop) where
  size : ℕ
  positive : 0 < size
  widths : V → ℕ
  labels : (Σ v, Fin (widths v)) ≃ Fin size
  mat : Square size
  psd : mat.PosSemidef
  entries : ∀ i j, F.admits (mat i j)
  identity : ∀ v, block ℂ labels v v mat = 1
  edges : ∀ v u, E v u → block ℂ labels v u mat = 0

/-- Coordinate isometry of the v-th block. -/
def insertBlock (e : (Σ v, Fin (r v)) ≃ Fin n) (v : V) : Block ℂ n (r v) :=
  (1 : Square n).submatrix id fun i => e ⟨v,i⟩

def above (h : H.PosSemidef) (t : ℝ) :=
  (Finset.univ.filter fun i => t < h.isHermitian.eigenvalues i).card

def ratio (g : Gram F E) (t : ℝ) := (g.size:ℝ) / above g.psd t

def fraction (g : Gram F E) (t : ℝ) := 1 - (above g.psd t:ℝ)/g.size

def zeroCap (E : V → V → Prop) (D : ℕ) (t : ℝ) :=
  sSup {z | ∃ g : Gram .complex E, above g.psd t ≤ D ∧ fraction g t = z}

def gramCost (E : V → V → Prop) (t τ : ℝ) : ℕ∞ :=
  ⨅ g : {g : Gram .complex E // τ ≤ ratio g t}, (above g.val.psd t : ℕ∞)

end BoundaryDomains.Bounds.Spectral
