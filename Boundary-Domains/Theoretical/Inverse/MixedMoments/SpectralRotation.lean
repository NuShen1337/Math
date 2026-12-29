import Theoretical.Inverse.Averages.TwoPhases
import Theoretical.Inverse.MixedMoments.BalancedWalk

/-! # A bounded commutator from the centered eigenvalues -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Forms Finset

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ} {H : Square d}

theorem diagonal_norm (U : Frame d) (a : Fin d → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    ‖resolve U a‖ ≤ b ↔ ∀ i, |a i| ≤ b := by
  let φ := Unitary.conjStarAlgAut ℂ (Square d) U
  change ‖φ (diagonal fun i => (a i:ℂ))‖ ≤ b ↔ _
  rw [StarAlgEquiv.norm_map,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hb]
  simp [Real.norm_eq_abs]

theorem rotate (U : Frame d) (σ : Equiv.Perm (Fin d)) (a : Fin d → ℝ) :
    ∃ W : Frame d, W.val * resolve U a * star W.val = resolve U (a ∘ σ) := by
  let r := Equiv.refl (Fin d)
  let P : Square d := (1 : Square d).submatrix σ r
  let φ := Unitary.conjStarAlgAut ℂ (Square d) U
  have he (M : Square d) : P * M * star P = M.submatrix σ σ := by
    have h : P*M = M.submatrix σ r := by
      have hx := submatrix_mul_equiv (1 : Square d) M σ r r
      rw [Matrix.one_mul] at hx
      exact hx
    rw [h,star_eq_conjTranspose,show Pᴴ = (1 : Square d).submatrix r σ by
      rw [show P = (1 : Square d).submatrix σ r from rfl,conjTranspose_submatrix,
        conjTranspose_one],submatrix_mul_equiv,Matrix.mul_one]
  have hp : P * star P = 1 := by simpa using (he 1).trans (submatrix_one_equiv σ)
  have hw : φ P ∈ unitary (Square d) := by
    exact ⟨by rw [← map_star,← map_mul,mul_eq_one_comm.mp hp,map_one],
      by rw [← map_star,← map_mul,hp,map_one]⟩
  refine ⟨⟨_,hw⟩,?_⟩
  change φ P * φ (diagonal fun i => (a i:ℂ)) * star (φ P) = _
  rw [← map_star,← map_mul,← map_mul,he,submatrix_diagonal_equiv]
  rfl

theorem centered_rotation [NeZero d] (hH : H.IsHermitian) :
    ∃ (W : Frame d) (B : Square d), ‖B‖ ≤ 2*‖H‖ ∧
      W.val * B * star W.val - B = H - (H.trace / d) • (1 : Square d) := by
  let U := hH.eigenvectorUnitary
  let a := hH.eigenvalues
  let μ := (∑ i, a i) / d
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have he : H = resolve U a := hH.spectral_theorem
  have ha : ∀ i, |a i| ≤ ‖H‖ := (diagonal_norm U a _ (norm_nonneg _)).mp (by rw [← he])
  have hm : |μ| ≤ ‖H‖ := by
    unfold μ
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    refine (abs_sum_le_sum_abs a _).trans ((sum_le_sum (s := univ) (fun i _ => ha i)).trans ?_)
    simp [mul_comm]
  have hc (i) : |a i - μ| ≤ 2*‖H‖ := (abs_sub _ _).trans (by linarith [ha i])
  have hs : ∑ i, (a i-μ) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold μ
    field_simp
    ring
  have ht : H.trace / d = (μ:ℂ) := by
    rw [he,resolve,trace_mul_cycle,frame_cancel,Matrix.one_mul,trace_diagonal]
    simp [μ]
  obtain ⟨σ,g,hg,hf⟩ := bounded_cycle hc hs
  obtain ⟨W,hw⟩ := rotate U σ g
  refine ⟨W,resolve U g,(diagonal_norm U g _ (by positivity)).mpr hg,?_⟩
  rw [hw,ht,he,← resolve_const U,resolve_sub,resolve_sub]
  exact congrArg (resolve U) (funext hf)

end BoundaryDomains.Moment
