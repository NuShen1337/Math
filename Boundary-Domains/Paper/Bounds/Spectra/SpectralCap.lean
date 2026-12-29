import Paper.Bounds.Spectra.CapWitness

/-! # Two-sided spectral tests for values and inverse costs -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

variable [Fintype V] [Nonempty V] {Δ : ℕ}

/-- Volume III, Theorem 13.2, with an arbitrary positive degree bound. -/
theorem spectral_cap (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (hb : ∀ u, degree E u ≤ Δ) (hΔ : 0 < Δ) (hD : 0 < D) (ht : 0 ≤ t) (ht' : t < 1) :
    capped .complex E D (t/(2*Δ)) ≤ 1/(1-zeroCap E D t) ∧
    1/(1-zeroCap E D t) ≤ capped .complex E D (t/(1-t)) := by
  have hw := div_nonneg ht (sub_pos.mpr ht').le
  obtain ⟨hu,hv⟩ := recover_bound (cap_pos hL hD hw) (cap_fraction hs hL hD ht ht')
  refine ⟨capped_le hD ?_,hv⟩
  intro d hd hd'
  have hΔ' : 0 < 2*(Δ:ℝ) := by positivity
  obtain ⟨g,hg,hx⟩ := capped_input hs hL hb (div_nonneg ht hΔ'.le)
    (mul_div_cancel₀ t hΔ'.ne').le ht' hd
  rw [← inverse_fraction] at hx
  exact hx.trans (one_div_le_one_div_of_le (sub_pos.mpr hu)
    (sub_le_sub_left (le_cap_fraction ht' (hg.trans hd')) _))

theorem spectral_cost (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (hb : ∀ u, degree E u ≤ Δ) (hΔ : 0 < Δ) (hw : 0 ≤ w)
    (hw' : w < 1/(2*Δ)) (τ : ℝ) :
    gramCost E (2*Δ*w) τ ≤ cost .complex E w τ ∧
      cost .complex E w τ ≤ gramCost E (w/(1+w)) τ := by
  constructor
  · unfold cost
    split
    · rename_i h
      have hr := Nat.find_spec h
      have ht : 2*(Δ:ℝ)*w < 1 := by
        rw [mul_comm]
        exact (lt_div_iff₀ (by positivity)).mp hw'
      obtain ⟨g,hg,hx⟩ := capped_input hs hL hb hw le_rfl ht hr.1
      have hτ := ((reaches_iff hr.1 hw).mp hr).trans hx
      unfold gramCost
      exact (iInf_le _ ⟨g,hτ⟩).trans (ENat.natCast_le_natCast.mpr hg)
    · exact le_top
  · have ht : w/(1+w) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have he : w/(1+w)/(1-w/(1+w)) = w := by
      field_simp
      ring
    unfold gramCost
    apply le_iInf
    intro j
    obtain ⟨P,hp,_,he'⟩ := cut_table j.val (by positivity) ht
    rw [he] at hp
    exact Reaches.cost_le ⟨above_pos j.val ht,P,hp,j.property.trans_eq he'.symm⟩

theorem strict_cap (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) (hD : 0 < D) :
    1/(1-zeroCap E D 0) = capped .complex E D 0 := by
  have h := spectral_cap hs hL (degree_upper E) Fintype.card_pos hD (le_refl 0) zero_lt_one
  simp only [zero_div] at h
  exact le_antisymm h.2 h.1

theorem strict_cost (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) (τ : ℝ) :
    gramCost E 0 τ = cost .complex E 0 τ := by
  have h := spectral_cost hs hL (degree_upper E) Fintype.card_pos (le_refl 0) (by positivity) τ
  simp only [mul_zero,zero_div] at h
  exact le_antisymm h.1 h.2

end BoundaryDomains.Bounds.Spectral
