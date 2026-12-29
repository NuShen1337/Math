import Paper.Bounds.Arithmetic.SharpShift

/-! # The zero mass at a prescribed factor field -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology LogPotential

def eigenList (g : Gram F E) : Spectrum :=
  LogPotential.read g.psd g.positive (trace_size g)

def spectraOf (F : Coeff) (E : V → V → Prop) := Set.range (@eigenList V E F)

theorem le_mass_sup (g : Gram F E) (t : ℝ) :
    fraction g t ≤ upper (mass t) (spectraOf F E) := by
  rw [← zero_fraction]
  exact le_csSup (bdd_mass (spectraOf F E) t) ⟨eigenList g,⟨g,rfl⟩,rfl⟩

theorem sup_mass_le (h : (spectraOf F E).Nonempty)
    (he : ∀ g : Gram F E, fraction g t ≤ x) :
    upper (mass t) (spectraOf F E) ≤ x := by
  apply csSup_le (h.image _)
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  exact (zero_fraction g t).trans_le (he g)

variable [Fintype V] [Nonempty V]

theorem nonempty (F : Coeff) (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) :
    (spectraOf F E).Nonempty := by
  obtain ⟨P,hp,hv⟩ := trivial_input F hL (le_refl 1)
  obtain ⟨g,_⟩ := strict_input hs hL hp (by rw [hv];norm_num)
  exact ⟨_,g,rfl⟩

theorem strict_pos (F : Coeff) (hL : ∀ v, ¬E v v) : 0 < strict F E := by
  obtain ⟨P,hp,he⟩ := trivial_input F hL (le_refl 1)
  exact lt_of_lt_of_le (by rw [he];norm_num : 0 < score P) (hp.le_envelope (le_refl 1))

theorem fixed_mass (F : Coeff) (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) :
    upper (mass 0) (spectraOf F E) = 1-1/strict F E := by
  have hp := strict_pos F hL
  have hu := sup_mass_le (t := 0) (nonempty F hs hL)
    (fun g => (score_conversion g zero_lt_one hp).mpr (strict_ratio g))
  have hl := (recover_bound hp hu).1
  refine le_antisymm hu ?_
  rw [sub_le_comm,← le_one_div hp (sub_pos.mpr hl)]
  apply envelope_le le_rfl
  intro d hd P hP
  obtain ⟨Q,hq,he,hpos⟩ := positive_optimizer F hL hd (le_refl 0)
  obtain ⟨g,_,hg⟩ := strict_input hs hL hq hpos
  rw [← inverse_fraction] at hg
  exact (hP.le_optimum.trans_eq he.symm).trans (hg.trans
    (one_div_le_one_div_of_le (sub_pos.mpr hl) (sub_le_sub_left (le_mass_sup g 0) _)))

end BoundaryDomains.Bounds.Spectral
