import Theoretical.Foundations.Costs.OptimalCut

/-! # Rules for counting singular values with a common threshold -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ} {A B P L R : Square d} {z w : ℝ}

theorem badCount_mono (A : Square d) (hz : 0 ≤ z) (hw : z ≤ w) :
    badCount A w ≤ badCount A z := by
  obtain ⟨B,hb,hr⟩ := spectral_cut A hz
  exact (badCount_le_rank (hb.trans hw)).trans hr

theorem badCount_add (A B : Square d) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    badCount (A+B) (z+w) ≤ badCount A z + badCount B w := by
  obtain ⟨C,hc,hcr⟩ := spectral_cut A hz
  obtain ⟨D,hd,hdr⟩ := spectral_cut B hw
  have h : ‖(A+B)-(C+D)‖ ≤ z+w := by
    rw [show A+B-(C+D) = (A-C)+(B-D) by abel]
    exact (norm_add_le _ _).trans (add_le_add hc hd)
  exact (badCount_le_rank h).trans ((RankCost.add _ _).trans (Nat.add_le_add hcr hdr))

theorem badCount_adjoint_le (A : Square d) (hz : 0 ≤ z) :
    badCount Aᴴ z ≤ badCount A z := by
  obtain ⟨B,hb,hr⟩ := spectral_cut A hz
  have h : ‖Aᴴ-Bᴴ‖ ≤ z := by rwa [← conjTranspose_sub,l2_opNorm_conjTranspose]
  exact (badCount_le_rank h).trans ((rank_conjTranspose _).le.trans hr)

theorem badCount_adjoint (A : Square d) (hz : 0 ≤ z) :
    badCount Aᴴ z = badCount A z := by
  refine le_antisymm (badCount_adjoint_le A hz) ?_
  simpa using badCount_adjoint_le Aᴴ hz

theorem badCount_contract (A : Square d) (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hz : 0 ≤ z) :
    badCount (L*A*R) z ≤ badCount A z := by
  obtain ⟨B,hb,hr⟩ := spectral_cut A hz
  have h : ‖L*A*R-L*B*R‖ ≤ z := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hR).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hb)))
  exact (badCount_le_rank h).trans
    ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr))

theorem badCount_scalar_le (A : Square d) (c : ℂ) (hz : 0 ≤ z) :
    badCount (c • A) (‖c‖ * z) ≤ badCount A z := by
  obtain ⟨B,hb,hr⟩ := spectral_cut A hz
  have h : ‖c • A - c • B‖ ≤ ‖c‖ * z := by
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  by_cases hc : c = 0
  · subst c
    rw [zero_smul, badCount_zero (by simp)]
    exact Nat.zero_le _
  have h' := badCount_le_rank h
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)] at h'
  exact h'.trans hr

theorem badCount_scalar (A : Square d) {c : ℂ} (hc : c ≠ 0) (hz : 0 ≤ z) :
    badCount (c • A) (‖c‖ * z) = badCount A z := by
  refine le_antisymm (badCount_scalar_le A c hz) ?_
  have h := badCount_scalar_le (c • A) c⁻¹ (mul_nonneg (norm_nonneg c) hz)
  rwa [inv_smul_smul₀ hc,norm_inv,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)] at h

theorem IsProjection.badCount (hp : IsProjection P) (hz : 0 ≤ z) (hw : z < 1) :
    BoundaryDomains.badCount P z = P.rank := by
  obtain ⟨B,hb,hr⟩ := spectral_cut P hz
  exact le_antisymm ((badCount_mono P le_rfl hz).trans (badCount_at_zero P).le)
    ((hp.rank_of_close (hb.trans_lt hw)).trans hr)

end BoundaryDomains
