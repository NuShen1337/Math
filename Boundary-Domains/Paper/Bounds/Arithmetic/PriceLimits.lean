import Paper.Bounds.Arithmetic.HeightLaw
import Paper.Bounds.Spectra.TwoReadings

/-! # Real algebraic moving spectra and extended lower limits of the prices -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Filter Topology LogPotential

variable {V : Type} {E : V → V → Prop} [Fintype V] [Nonempty V]

/-- The two inclusions used in III 14 apply to the entire family of spectra. -/
theorem algebraic_readings (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) :
    let S := Set.range fun j : AlgFamily E => eigenList j.val
    upper (mass 0) S = 1-1/algValue E ∧
    Tendsto (fun t => upper (mass t) S) (𝓝[>] 0) (𝓝 (1-1/soft .complex E)) ∧
    Tendsto (fun s => upper (potential s) S) (𝓝[>] 0) (𝓝 (1-1/soft .complex E)) := by
  let S := Set.range fun j : AlgFamily E => eigenList j.val
  have hn : S.Nonempty := by
    let _ := alg_nonempty hL
    exact Set.range_nonempty _
  have hl : spectraOf .rational E ⊆ S := by
    rintro _ ⟨g,rfl⟩
    let g' : Gram .real E :=
      ⟨g.size,g.positive,g.widths,g.labels,g.mat,g.psd,
        fun i j => (RealAlg.rational (g.entries i j)).real,g.identity,g.edges⟩
    exact ⟨⟨g',fun i j => (RealAlg.rational (g.entries i j)).integral⟩,rfl⟩
  have hu : S ⊆ spectraOf .real E := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  have hm : Tendsto (fun t => upper (mass t) S) (𝓝[>] 0) (𝓝 (1-1/soft .complex E)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (spectral_readings .rational hs hL).2.1 (spectral_readings .real hs hL).2.1
    · exact fun t => csSup_le_csSup (bdd_mass S t) ((nonempty .rational hs hL).image _)
        (Set.image_mono hl)
    · exact fun t => csSup_le_csSup (bdd_mass _ t) (hn.image _) (Set.image_mono hu)
  exact ⟨alg_zero_mass hL,hm,(tendsto_nhds_unique (threshold_limit hn) hm) ▸ moving hn⟩

/-- The lower limit is taken in the extended reals. No uniform upper bound
on the price of the moving witnesses is required. -/
theorem price_liminf {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ x < a, ∀ᶠ s in 𝓝[>] (0:ℝ), x < f s) :
    (a : EReal) ≤ liminf (fun s => (f s : EReal)) (𝓝[>] 0) := by
  by_contra! hlt
  obtain ⟨x,hx,ha⟩ := EReal.exists_between_coe_real hlt
  apply hx.not_ge
  exact le_liminf_of_le (h := (h x (EReal.coe_lt_coe_iff.mp ha)).mono fun _ hu =>
    EReal.coe_le_coe_iff.mpr hu.le)

theorem rational_price_liminf (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    {g : ℝ → Gram .rational E}
    (hg : Tendsto (fun s => potential s (eigenList (g s))) (𝓝[>] 0) (𝓝 (1-1/soft .complex E)))
    (W : AlgebraicGram → ℝ) (hw : W = firstPrice ∨ W = (fun j => secondPrice j)) :
    (((soft .complex E - strict .rational E)/(strict .rational E * soft .complex E) : ℝ) : EReal) ≤
      liminf (fun s => (LogPotential.cost s (W (rationalInput (g s))) (eigenList (g s)) : EReal))
        (𝓝[>] 0) := by
  exact price_liminf fun _ hx => rational_price_floor hs hL hg hx W hw

theorem algebraic_price_liminf (hL : ∀ v, ¬E v v) {g : ℝ → AlgFamily E}
    (hg : Tendsto (fun s => potential s (eigenList (g s).val)) (𝓝[>] 0)
      (𝓝 (1-1/soft .complex E)))
    (W : AlgebraicGram → ℝ) (hw : W = firstPrice ∨ W = (fun j => secondPrice j)) :
    (((soft .complex E - algValue E)/(algValue E * soft .complex E) : ℝ) : EReal) ≤
      liminf (fun s =>
        (LogPotential.cost s (W (algebraicInput (g s))) (eigenList (g s).val) : EReal))
        (𝓝[>] 0) := by
  exact price_liminf fun _ hx => algebraic_price_floor hL hg hx W hw

end BoundaryDomains.Bounds.Spectral
