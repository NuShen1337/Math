import Paper.Bounds.Spectra.MovingMass

/-! # The two limits and their graph values -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology LogPotential

theorem finite_reading (g : Gram F E) :
    Tendsto (fun s => potential s (eigenList g)) (𝓝[>] 0) (𝓝 (fraction g 0)) := by
  rw [← zero_fraction]
  exact fixed _

variable [Fintype V] [Nonempty V]

/-- Volume III, Theorem 14.1. A fixed matrix gives the strict value after taking the
supremum. The other order of limits gives the common approximate value. -/
theorem spectral_readings (F : Coeff) (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) :
    upper (mass 0) (spectraOf F E) = 1-1/strict F E ∧
    Tendsto (fun t => upper (mass t) (spectraOf F E)) (𝓝[>] 0)
      (𝓝 (1-1/soft .complex E)) ∧
    Tendsto (fun s => upper (potential s) (spectraOf F E)) (𝓝[>] 0)
      (𝓝 (1-1/soft .complex E)) := by
  have hn := nonempty F hs hL
  rw [← all_orders F hs hL]
  exact ⟨fixed_mass F hs hL,threshold_limit hn,moving hn⟩

theorem gap_conversion (F : Coeff) (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) :
    soft .complex E - strict F E = strict F E * soft .complex E *
      ((1-1/soft .complex E) - upper (mass 0) (spectraOf F E)) := by
  have hA := strict_pos F hL
  have ha := (strict_pos .complex hL).trans_le (strict_le_soft .complex E)
  rw [fixed_mass F hs hL]
  field_simp
  ring

end BoundaryDomains.Bounds.Spectral
