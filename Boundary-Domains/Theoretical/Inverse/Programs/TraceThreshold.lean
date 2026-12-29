import Theoretical.Inverse.Programs.ProgramPrice

/-! # Comparing Hilbert–Schmidt error with the threshold rank -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {V J : Type*} {d : ℕ} {F : Coeff} {L : J → Expr V}
  {t s : ℝ} {X : Table V d}

theorem hs_nonneg (A : Square d) : 0 ≤ hsSquare A := by
  rw [hsSquare, ← squaredValues_sum]
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    eigenvalues_conjTranspose_mul_self_nonneg _ _) (by positivity)

theorem value_le_sq (A : Square d) (i : Fin d) : squaredValues A i ≤ ‖A‖^2 := by
  obtain ⟨U,hu⟩ := diagonalized A
  have h : ‖(A * U.val)ᴴ * (A * U.val)‖ ≤ ‖A‖^2 := by
    rw [l2_opNorm_conjTranspose_mul_self,CStarRing.norm_mul_coe_unitary,sq]
  rw [hu,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (sq_nonneg _)] at h
  have hv := h i
  rw [Complex.norm_real,Real.norm_eq_abs] at hv
  exact (le_abs_self _).trans hv

theorem hs_threshold (A : Square d) (t : ℝ) (hd : 0 < d) :
    t^2 * ((badCount A t : ℝ)/d) ≤ hsSquare A ∧
      hsSquare A ≤ t^2 + ‖A‖^2 * ((badCount A t : ℝ)/d) := by
  have hd' : 0 < (d:ℝ) := by positivity
  constructor
  · rw [← mul_div_assoc,mul_comm]
    exact div_le_div_of_nonneg_right (badCount_trace A t) hd'.le
  have h : ∑ i, squaredValues A i ≤ ∑ i, (t^2 +
      if t^2 < squaredValues A i then ‖A‖^2 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact (value_le_sq A i).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [add_zero]; exact le_of_not_gt ‹_›
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
  rw [hsSquare,← squaredValues_sum,div_le_iff₀ hd',badCount]
  exact h.trans_eq (by field_simp)

variable [Fintype J]

theorem eval_hs_upper (L : J → Expr V) (t : ℝ) (hd : 0 < d)
    (hx : Feasible F X) (j : J) :
    hsSquare (eval X (L j)) ≤ t^2 + weight (L j)^2*((numerator L t X : ℝ)/d) := by
  refine (hs_threshold _ t hd).2.trans (add_le_add_right ?_ _)
  have h := eval_bound hx (L j)
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h _)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.single_le_sum (f := fun k => badCount (eval X (L k)) t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) (by positivity))
    (by positivity) (sq_nonneg _)

theorem eval_hs_lower (L : J → Expr V) (t : ℝ) (hd : 0 < d) (X : Table V d) :
    t^2 * ((numerator L t X : ℝ)/d) ≤ ∑ j, hsSquare (eval X (L j)) := by
  rw [numerator,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hs_threshold _ t hd).1

end BoundaryDomains.Program
