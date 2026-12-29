import Statement.Bounds.EndpointTest.EdgeCosts
import Theoretical.Foundations.Tables.Endpoints

/-! # Dual inequalities for the normalized rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem missing_fraction (hs : 0 < s) (hr : r ≤ s) :
    (((s-r : ℕ) : ℝ)/s) = 1 - (r:ℝ)/s := by
  rw [Nat.cast_sub hr,sub_div,div_self (by positivity)]

theorem benchmark_le [Fintype V] (hb : 0 < b) (hk : 0 < k) (hs : 0 < s)
    (h : (k : ℝ)/b * (((s - M.rank : ℕ) : ℝ)/s) ≤ strict F G) :
    benchmark F G b k t ≤ rankValue M / (t+2 : ℝ) := by
  have hr : M.rank ≤ s := by simpa using Matrix.rank_le_card_width M
  rw [missing_fraction hs hr,mul_comm] at h
  have ha := (le_div_iff₀ (show 0 < (k : ℝ)/b by positivity)).mpr h
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold rankValue
  exact max_le (by positivity) (by linarith)

theorem le_benchmark [Fintype V] (hb : 0 < b) (hk : 0 < k)
    (h : ∀ d, 0 < d → ∀ P : Table V d, Fits F G 0 P →
      y ≤ (1 - min 1 (score P / ((k : ℝ)/b))) / (t+2 : ℝ)) :
    y ≤ benchmark F G b k t := by
  apply (le_div_iff₀ (show 0 < (t+2 : ℝ) by positivity)).mpr
  by_cases hy : y ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hy (by positivity)).trans (le_max_left _ _)
  have hy' : 0 < y*(t+2 : ℝ) := mul_pos (lt_of_not_ge hy) (by positivity)
  have he : strict F G ≤ (1-y*(t+2 : ℝ)) * ((k : ℝ)/b) := by
    apply envelope_le le_rfl
    intro d hd P hp
    have hu := (le_div_iff₀ (show 0 < (t+2 : ℝ) by positivity)).mp (h d hd P hp)
    apply (div_le_iff₀ (by positivity)).mp
    rcases min_choice (1:ℝ) (score P / ((k : ℝ)/b)) with hs|hs <;> linarith
  apply le_trans _ (le_max_right _ _)
  have hv := (div_le_iff₀ (show 0 < (k : ℝ)/b by positivity)).mpr he
  linarith

end BoundaryDomains.Bounds.Capacity
