import Paper.Bounds.Spectra.GramCells

/-! # A degree bound for the whole off-diagonal correction -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

variable [Fintype V] {Δ : ℕ}

theorem pair_sum {L R : V → V → Square n}
    (h : ∀ u v, L u v + L v u ≤ R u v + R v u) :
    ∑ u, ∑ v, L u v ≤ ∑ u, ∑ v, R u v := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) fun v _ => h u v
  simp only [Finset.sum_add_distrib] at he
  rw [Finset.sum_comm (f := fun u v => L v u),Finset.sum_comm (f := fun u v => R v u),
    ← two_smul ℝ,← two_smul ℝ] at he
  exact (smul_le_smul_iff_of_pos_left (by norm_num : (0:ℝ) < 2)).mp he

theorem mask_bound (e : (Σ v, Fin (r v)) ≃ Fin n)
    (hs : ∀ u v, E u v → E v u) (hd : ∀ u, degree E u ≤ Δ)
    (hh : H.IsHermitian) (hw : 0 ≤ w)
    (h : ∀ v u, E v u → ‖block ℂ e v u H‖ ≤ w) :
    masked E e H ≤ ((Δ:ℝ)*w) • (1 : Square n) := by
  let R (u v : V) := if E u v then w • cell e u else 0
  refine le_trans (b := ∑ u, ∑ v, R u v) ?_ ?_
  · apply pair_sum
    intro u v
    dsimp only [R]
    by_cases he : E u v
    · simp only [he,hs _ _ he,ite_true,← smul_add]
      have hp := cell_projection e u
      have hq := cell_projection e v
      have ha := pair_shift hp hq
        (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.idem])
        (by rw [Matrix.mul_assoc,hq.idem])
        ((edge_norm e u v H).trans (h u v he))
      rwa [conjTranspose_mul,conjTranspose_mul,hp.hermitian,hq.hermitian,hh.eq,← Matrix.mul_assoc] at ha
    · have he' : ¬ E v u := fun h => he (hs v u h)
      simp [he,he']
  · rw [← cell_sum e,Finset.smul_sum]
    apply Finset.sum_le_sum
    intro u _
    dsimp only [R]
    rw [← Finset.sum_filter,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hd u)) hw) (cell_projection e u).positive.nonneg

theorem mask_shift (e : (Σ v, Fin (r v)) ≃ Fin n)
    (hs : ∀ u v, E u v → E v u) (hd : ∀ u, degree E u ≤ Δ)
    (hh : H.IsHermitian) (hw : 0 ≤ w)
    (h : ∀ v u, E v u → ‖block ℂ e v u H‖ ≤ w) :
    let L := ((Δ:ℝ)*w) • (1 : Square n) - masked E e H
    0 ≤ L ∧ ‖L‖ ≤ 2*(Δ:ℝ)*w := by
  have hp := sub_nonneg.mpr (mask_bound e hs hd hh hw h)
  refine ⟨hp,(CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) hp).mpr ?_⟩
  have he := mask_bound e hs hd hh.neg hw (fun v u hv => by
    rw [map_neg,norm_neg];exact h v u hv)
  have hn : masked E e (-H) = -masked E e H := by
    simp [masked,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split <;> simp
  rw [hn] at he
  rw [Algebra.algebraMap_eq_smul_one,show 2*(Δ:ℝ)*w = Δ*w+Δ*w by ring,add_smul,sub_eq_add_neg]
  exact add_le_add_right he _

end BoundaryDomains.Bounds.Spectral
