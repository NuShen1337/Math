import Paper.Foundations.Packing.OddCycle

/-! # Dimension dependence at the first odd-cycle threshold -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix Finset Real
open scoped Classical Matrix Matrix.Norms.L2Operator

theorem jump_lt_one {k : ℕ} (hk : 1 ≤ k) : jump k < 1 := by
  have ha : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl : π/(2*(2*(k:ℝ)+1)) < π/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos ha pi_pos]
  have hs := strictMonoOn_sin
    (show π/(2*(2*(k:ℝ)+1)) ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨(neg_nonpos.mpr (by positivity : 0 ≤ π/2)).trans (by positivity),hl.le⟩)
    (show π/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],le_rfl⟩) hl
  rw [sin_pi_div_two] at hs
  exact hs

theorem first_increase {F : Coeff} (hF : F = .real ∨ F = .complex)
    {k d : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    optimum F (edges k) d (jump k) = (k:ℝ) + ((d/2:ℕ):ℝ)/d ∧
    ((k:ℝ) < optimum F (edges k) d (jump k) ↔ 2 ≤ d) := by
  have hc : (2*k+1)*d/2 = k*d+d/2 := by
    rw [show (2*k+1)*d = 2*(k*d)+d by ring]
    omega
  rw [odd_cycle hF k d hd (jump_positive k).le,ite_eq_right (lt_irrefl _),
    ite_eq_left (jump_lt_one hk),hc,Nat.cast_add,Nat.cast_mul,add_div,
    mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨rfl,?_⟩
  rw [lt_add_iff_pos_right,lt_div_iff₀ (by positivity : 0 < (d:ℝ)),zero_mul,
    Nat.cast_pos]
  omega

theorem order_drop {F : Coeff} (hF : F = .real ∨ F = .complex)
    {k : ℕ} (hk : 1 ≤ k) :
    optimum F (edges k) 3 (jump k) < optimum F (edges k) 2 (jump k) := by
  rw [(first_increase hF hk (by decide : 0 < 3)).1,
    (first_increase hF hk (by decide : 0 < 2)).1]
  norm_num

end BoundaryDomains.Cycle
