import Statement.Bounds.Spectra.SpectralData

/-! # Low spectral counts for incoming tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset Spectral
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {R : V → Finset V}
  {d Δ : ℕ} {H A B : Square d} {P D : Table V d} {z w : ℝ}

def incoming (R : V → Finset V) (D : Table V d) (v : V) : Square d :=
  1 - D v + ∑ u ∈ R v, D u

def lowCount (h : H.PosSemidef) (z : ℝ) : ℕ :=
  (univ.filter fun i => h.isHermitian.eigenvalues i ≤ z).card

def readings [Fintype V] (R : V → Finset V) (d : ℕ) (z : ℝ) : Set ℝ :=
  {x | ∃ D : Table V d, (∀ i, 0 ≤ D i ∧ D i ≤ 1) ∧
    ∃ h : ∀ i, (incoming R D i).PosSemidef, (↑(∑ i, lowCount (h i) z) : ℝ) / d = x}

def value [Fintype V] (R : V → Finset V) (d : ℕ) (z : ℝ) := sSup (readings R d z)

def allOrders [Fintype V] (R : V → Finset V) (z : ℝ) :=
  sSup {x | ∃ d : ℕ, 0 < d ∧ value R d z = x}

end BoundaryDomains.Bounds.Oriented
