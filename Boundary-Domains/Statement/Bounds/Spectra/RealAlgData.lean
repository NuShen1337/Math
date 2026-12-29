import Statement.Bounds.Spectra.SpectralData
import Statement.Bounds.Spectra.ArithmeticSpectrum

/-! # The real algebraic subfield as an additional exact coefficient choice -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology LogPotential

structure RealAlg (z : ℂ) : Prop where
  real : Coeff.real.admits z
  integral : IsIntegral ℚ z

def algScores [Fintype V] (E : V → V → Prop) :=
  {p : ℝ | ∃ (d : ℕ) (_ : 0 < d) (P : Table V d),
    Fits .real E 0 P ∧ (∀ v i j, RealAlg (P v i j)) ∧ score P = p}

def algValue [Fintype V] (E : V → V → Prop) := sSup (algScores E)

abbrev AlgFamily (E : V → V → Prop) :=
  {g : Gram .real E // ∀ i j, IsIntegral ℚ (g.mat i j)}

end BoundaryDomains.Bounds.Spectral
