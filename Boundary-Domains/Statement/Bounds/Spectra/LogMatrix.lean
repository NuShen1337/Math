import Statement.Bounds.Spectra.LogData

/-! # Reading the potential and the pseudodeterminant from an actual matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

open Matrix Polynomial
open scoped ComplexOrder Matrix

variable {n : ℕ} {H : Square n}

def read (hH : H.PosSemidef) (hn : 0 < n) (ht : H.trace = n) : Spectrum where
  size := n
  positive := hn
  value := hH.isHermitian.eigenvalues
  nonneg := hH.eigenvalues_nonneg
  trace := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_natCast,← ht,hH.isHermitian.trace_eq_sum_eigenvalues]
    rfl

end BoundaryDomains.Bounds.LogPotential
