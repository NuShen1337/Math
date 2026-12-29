import Theoretical.Foundations.RankObstruction.Integral
import Theoretical.Bounds.Compression.Energy

/-! # From entrywise errors to operator norm -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem norm_le_trace (h : P.PosSemidef) : ‖P‖ ≤ P.trace.re := by
  have ht : P.trace.re = ∑ i, h.1.eigenvalues i := by
    rw [h.1.trace_eq_sum_eigenvalues]
    simp
  have hn : 0 ≤ ∑ i, h.1.eigenvalues i := sum_nonneg fun i _ => h.eigenvalues_nonneg i
  rw [ht]
  conv_lhs => rw [h.1.spectral_theorem,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  change ‖(h.1.eigenvalues i:ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (f := h.1.eigenvalues) (fun j _ => h.eigenvalues_nonneg j)
    (Finset.mem_univ _)

theorem op_sq_le_entries (A : Block ℂ d r) :
    ‖A‖^2 ≤ ∑ j, ∑ i, ‖A i j‖^2 := by
  rw [sq,← l2_opNorm_conjTranspose_mul_self,← Bounds.energy_entries]
  exact norm_le_trace (posSemidef_conjTranspose_mul_self A)

theorem half_grid_bound (hr : r ≤ d) (he : ∀ i j, ‖A i j‖ ≤ 1/2) : ‖A‖ ≤ (d:ℝ)/2 := by
  have hh : ‖A‖^2 ≤ ∑ _j : Fin r, ∑ _i : Fin d, ((1:ℝ)/2)^2 := by
    refine (op_sq_le_entries A).trans (sum_le_sum fun j _ => sum_le_sum fun i _ => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (he _ _) _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hv : (r:ℝ) ≤ d := by exact_mod_cast hr
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine hh.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg d)]

end BoundaryDomains.GridCost
