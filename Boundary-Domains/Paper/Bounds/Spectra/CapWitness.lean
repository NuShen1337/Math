import Paper.Bounds.Spectra.GramInput
import Paper.Foundations.Resources.Stability

/-! # Comparing the column fraction with a physical dimension cap -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem score_conversion (g : Gram F E) (ht : t < 1) (hx : 0 < x) :
    fraction g t ≤ 1-1/x ↔ ratio g t ≤ x := by
  rw [← inverse_fraction]
  have hz := sub_pos.mpr (fraction_lt g ht)
  rw [le_sub_comm,one_div_le hx hz]

theorem ratio_fraction (g : Gram F E) (ht : t < 1) (hx : 0 < x) :
    x ≤ ratio g t ↔ 1-1/x ≤ fraction g t := by
  rw [← inverse_fraction,le_one_div hx (sub_pos.mpr (fraction_lt g ht)),sub_le_comm]

theorem recover_bound (hx : 0 < x) (h : t ≤ 1-1/x) :
    t < 1 ∧ 1/(1-t) ≤ x := by
  have ht := h.trans_lt (sub_lt_self _ (one_div_pos.mpr hx))
  exact ⟨ht,(one_div_le (sub_pos.mpr ht) hx).mpr (by linarith)⟩

variable [Fintype V] [Nonempty V] {Δ : ℕ}

theorem normalized_input (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (hb : ∀ u, degree E u ≤ Δ) (hw : 0 ≤ w) (ht : (1+(Δ:ℝ)*w)⁻¹ * (2*(Δ:ℝ)*w) ≤ t) (ht' : t < 1)
    (hd : 0 < d) :
    ∃ g : Gram .complex E, above g.psd t ≤ d ∧ optimum .complex E d w ≤ ratio g t := by
  obtain ⟨P,hp,he,hpos⟩ := positive_optimizer .complex hL hd hw
  obtain ⟨g,hg,hu⟩ := input_witness hs hL hb hw (by trivial) hp hpos ht ht'
  rw [he] at hu
  exact ⟨g,by simpa [copies] using hg,hu⟩

theorem capped_input (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (hb : ∀ u, degree E u ≤ Δ) (hw : 0 ≤ w) (ht : 2*(Δ:ℝ)*w ≤ t) (ht' : t < 1)
    (hd : 0 < d) :
    ∃ g : Gram .complex E, above g.psd t ≤ d ∧ optimum .complex E d w ≤ ratio g t := by
  have he : 1 ≤ 1+(Δ:ℝ)*w := le_add_of_nonneg_right (by positivity)
  exact normalized_input hs hL hb hw
    ((mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ he)).trans ht) ht' hd

theorem cap_pos (hL : ∀ v, ¬E v v) (hD : 0 < D) (hw : 0 ≤ w) :
    0 < capped F E D w := by
  obtain ⟨P,hp,he⟩ := trivial_input F hL hD
  exact lt_of_lt_of_le (by rw [he];exact zero_lt_one : 0 < score P)
    ((hp.widen hw).le_optimum.trans (optimum_le_capped F E hw hD le_rfl))

theorem cap_fraction (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) (hD : 0 < D)
    (ht : 0 ≤ t) (ht' : t < 1) :
    zeroCap E D t ≤ 1 - 1/capped .complex E D (t/(1-t)) := by
  obtain ⟨g,hg,_⟩ := capped_input hs hL (degree_upper E) (le_refl 0)
    (by simpa) ht' hD
  have hw := div_nonneg ht (sub_pos.mpr ht').le
  unfold zeroCap
  refine csSup_le ⟨fraction g t,g,hg,rfl⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨P,hp,_,he⟩ := cut_table f ht ht'
  exact (score_conversion f ht' (cap_pos hL hD hw)).mpr
    (he.symm.trans_le (hp.le_optimum.trans
      (optimum_le_capped .complex E hw (above_pos f ht') hf)))

omit [Fintype V] [Nonempty V] in
theorem le_cap_fraction {g : Gram .complex E} (ht : t < 1) (hd : above g.psd t ≤ D) :
    fraction g t ≤ zeroCap E D t := by
  unfold zeroCap
  refine le_csSup ?_ ⟨g,hd,rfl⟩
  exact ⟨1,by rintro _ ⟨f,_,rfl⟩; exact (fraction_lt f ht).le⟩

end BoundaryDomains.Bounds.Spectral
