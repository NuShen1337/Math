import Paper.Bounds.Arithmetic.HeightFamilies

/-! # A height penalty recovers the strict endpoint, Volume III, Theorem 14.3 -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology LogPotential

variable [Fintype V] [Nonempty V]

theorem rational_price (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (W : AlgebraicGram → ℝ) (hw : W = firstPrice ∨ W = (fun g => secondPrice g)) :
    Tendsto (fun s => ⨆ g : Gram .rational E,
        potential s (eigenList g) - LogPotential.cost s (W (rationalInput g)) (eigenList g))
      (𝓝[>] 0) (𝓝 (1-1/strict .rational E)) := by
  obtain ⟨_,g,_⟩ := nonempty .rational hs hL
  let _ : Nonempty (Gram .rational E) := ⟨g⟩
  rw [← fixed_mass .rational hs hL]
  exact priced_limit (J := Gram .rational E) rationalInput W hw

theorem algebraic_price (hL : ∀ v, ¬E v v)
    (W : AlgebraicGram → ℝ) (hw : W = firstPrice ∨ W = (fun g => secondPrice g)) :
    Tendsto (fun s => ⨆ j : AlgFamily E, potential s (eigenList j.val) -
        LogPotential.cost s (W (algebraicInput j)) (eigenList j.val))
      (𝓝[>] 0) (𝓝 (1-1/algValue E)) := by
  have := alg_nonempty hL
  rw [← alg_zero_mass hL]
  exact priced_limit (J := AlgFamily E) algebraicInput W hw

theorem rational_price_floor (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    {g : ℝ → Gram .rational E}
    (hg : Tendsto (fun s => potential s (eigenList (g s))) (𝓝[>] 0) (𝓝 (1-1/soft .complex E)))
    (hx : x < (soft .complex E - strict .rational E)/(strict .rational E * soft .complex E))
    (W : AlgebraicGram → ℝ) (hw : W = firstPrice ∨ W = (fun j => secondPrice j)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), x < LogPotential.cost s (W (rationalInput (g s))) (eigenList (g s)) :=
  cost_requirement rationalInput (strict_pos .rational hL)
    ((strict_pos .complex hL).trans_le (strict_le_soft .complex E))
    (fixed_mass .rational hs hL) (g := g) hg hx W hw

theorem algebraic_price_floor (hL : ∀ v, ¬E v v)
    {g : ℝ → AlgFamily E}
    (hg : Tendsto (fun s => potential s (eigenList (g s).val)) (𝓝[>] 0) (𝓝 (1-1/soft .complex E)))
    (hx : x < (soft .complex E - algValue E)/(algValue E * soft .complex E))
    (W : AlgebraicGram → ℝ) (hw : W = firstPrice ∨ W = (fun j => secondPrice j)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), x < LogPotential.cost s (W (algebraicInput (g s))) (eigenList (g s).val) :=
  cost_requirement algebraicInput (alg_positive hL)
    ((strict_pos .complex hL).trans_le (strict_le_soft .complex E))
    (alg_zero_mass hL) (g := g) hg hx W hw

end BoundaryDomains.Bounds.Spectral
