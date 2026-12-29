import Theoretical.Bounds.FlagMotion.NestedVolumes

/-! # A terminal eigenbasis separates all logarithmic increments -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor Forms
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}

theorem prefix_zero (hu : Zᴴ*Z = 1) (hn : n ≤ d) :
    prefixLog 1 Z hn = 0 := by
  simp [prefixLog,volume,prefix_ortho hu]

theorem prefix_diagonal (hn : n ≤ d) {f : Fin d → ℝ}
    (hg : (N*Z)ᴴ * (N*Z) = diagonal (fun i => (((f i)⁻¹ : ℝ):ℂ))) :
    (N*prefixFrame Z hn)ᴴ * (N*prefixFrame Z hn) =
      diagonal (fun j => (((f (Fin.castLE hn j))⁻¹:ℝ):ℂ)) := by
  ext i j
  change ((N*Z)ᴴ * (N*Z)) (Fin.castLE hn i) (Fin.castLE hn j) = _
  rw [hg,diagonal_apply,diagonal_apply]
  simp

theorem prefix_endpoint (hn : n ≤ d) {f : Fin d → ℝ} (hf : ∀ i, 0 < f i)
    (hg : (N*Z)ᴴ * (N*Z) = diagonal (fun i => (((f i)⁻¹ : ℝ):ℂ))) :
    prefixLog N Z hn = ∑ i : Fin n, Real.log (f (Fin.castLE hn i)) := by
  rw [prefixLog,volume,prefix_diagonal hn hg,det_diagonal,norm_prod,Real.log_prod]
  · simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hf _)),
      Real.log_inv,Finset.sum_neg_distrib,neg_neg]
  · intro j _
    exact norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (inv_ne_zero (hf _).ne'))

theorem flag_endpoint (h : M.PosDef) (he : M⁻¹ = Nᴴ*N) (i : Fin d) :
    flagGain N h.isHermitian.eigenvectorUnitary i = logList h i := by
  let U : Frame d := h.isHermitian.eigenvectorUnitary
  have hd : (N*(U : Square d))ᴴ * (N*(U : Square d)) =
      Matrix.diagonal (fun j => (((h.isHermitian.eigenvalues j)⁻¹:ℝ):ℂ)) := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Nᴴ N,← he,
      resolve_reciprocal h]
    unfold resolve
    change (U:Square d)ᴴ *((U:Square d)*_* (U:Square d)ᴴ)*(U:Square d) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,frame_cancel,Matrix.one_mul,
      Matrix.mul_assoc,frame_cancel,Matrix.mul_one]
  change flagGain N (U:Square d) i = _
  rw [flagGain,prefix_endpoint i.isLt h.eigenvalues_pos hd,
    prefix_endpoint i.isLt.le h.eigenvalues_pos hd]
  change (∑ j : Fin (i.val+1), Real.log (h.isHermitian.eigenvalues (Fin.castLE i.isLt j))) - _ = _
  rw [Fin.sum_univ_castSucc]
  have heq (j : Fin i.val) : Fin.castLE i.isLt j.castSucc = Fin.castLE i.isLt.le j := rfl
  simp only [heq,add_sub_cancel_left]
  rfl

end BoundaryDomains.Bounds.Flow
