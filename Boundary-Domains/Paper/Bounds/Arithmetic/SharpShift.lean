import Paper.Bounds.Spectra.SpectralCap

/-! # The improved window obtained by retaining the denominator of the common shift -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

variable [Fintype V] [Nonempty V] {Δ : ℕ}

theorem normalized_cap (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (hb : ∀ u, degree E u ≤ Δ) (hΔ : 0 < Δ) (hD : 0 < D) (ht : 0 ≤ t) (ht' : t < 1) :
    capped .complex E D (t/(Δ*(2-t))) ≤ 1/(1-zeroCap E D t) := by
  have hw := div_nonneg ht (sub_pos.mpr ht').le
  obtain ⟨hu,_⟩ := recover_bound (cap_pos hL hD hw) (cap_fraction hs hL hD ht ht')
  refine capped_le hD ?_
  intro d hd hd'
  have h2 : 0 < 2-t := by linarith
  have he : (1+(Δ:ℝ)*(t/(Δ*(2-t))))⁻¹ * (2*Δ*(t/(Δ*(2-t)))) = t := by
    rw [inv_mul_eq_div,div_eq_iff (by positivity)]
    field_simp
    ring
  obtain ⟨g,hg,hx⟩ := normalized_input hs hL hb (by positivity) he.le ht' hd
  rw [← inverse_fraction] at hx
  exact hx.trans (one_div_le_one_div_of_le (sub_pos.mpr hu)
    (sub_le_sub_left (le_cap_fraction ht' (hg.trans hd')) _))

theorem normalized_cost (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (hb : ∀ u, degree E u ≤ Δ) (hΔ : 0 < Δ) (hw : 0 ≤ w)
    (hw' : w < 1/Δ) (τ : ℝ) :
    gramCost E (2*Δ*w/(1+Δ*w)) τ ≤ cost .complex E w τ := by
  unfold cost
  split
  · rename_i h
    have hr := Nat.find_spec h
    have ht : 2*(Δ:ℝ)*w/(1+Δ*w) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [(lt_div_iff₀ (by positivity : (0:ℝ) < Δ)).mp hw']
    obtain ⟨g,hg,hx⟩ := normalized_input hs hL hb hw (by rw [inv_mul_eq_div]) ht hr.1
    have hτ := ((reaches_iff hr.1 hw).mp hr).trans hx
    unfold gramCost
    exact (iInf_le _ ⟨g,hτ⟩).trans (ENat.natCast_le_natCast.mpr hg)
  · exact le_top

theorem cap_attained (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) (hD : 0 < D)
    (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ g : Gram .complex E, above g.psd t ≤ D ∧ fraction g t = zeroCap E D t := by
  let S := {z | ∃ g : Gram .complex E, above g.psd t ≤ D ∧ fraction g t = z}
  obtain ⟨g,hg,_⟩ := capped_input hs hL (degree_upper E) (le_refl 0) (by simpa) ht' hD
  have hn : S.Nonempty := ⟨_,g,hg,rfl⟩
  have hf : S.Finite := by
    let f : ℕ × ℕ → ℝ := fun p => 1 - (p.1:ℝ)/p.2
    refine (((Set.finite_Iic D).prod (Set.finite_Iic (Fintype.card V * D))).image f).subset ?_
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨P,_,hr,_⟩ := cut_table a ht ht'
    have hh := (totalRank_le P).trans (Nat.mul_le_mul_left _ ha)
    simp only [totalRank,hr,size_sum a.labels] at hh
    exact ⟨(above a.psd t,a.size),⟨ha,hh⟩,rfl⟩
  exact hn.csSup_mem hf

end BoundaryDomains.Bounds.Spectral
