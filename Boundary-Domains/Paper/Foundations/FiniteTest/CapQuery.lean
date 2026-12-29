import Theoretical.Foundations.FiniteTest.CapRun
import Paper.Foundations.Resources.Stability

/-! # The rational output of the capped computation -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem running_nonneg (T : Graph) (z : ℚ) (k : ℕ) : 0 ≤ running T z k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

theorem value_le_running (T : Graph) (z : ℚ) (hd : 0 < d) (hk : d ≤ k) :
    value (T,d,z) ≤ running T z k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [running]
    rcases hk.eq_or_lt with rfl|ht
    · exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem running_le (T : Graph) (z : ℚ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ d, 0 < d → d ≤ k → (value (T,d,z) : ℝ) ≤ t) :
    (running T z k : ℝ) ≤ t := by
  induction k with
  | zero => simpa [running]
  | succ k ih =>
    rw [running,Rat.cast_max]
    exact max_le (ih fun d hd hdk => h d hd (by omega)) (h _ (by omega) le_rfl)

theorem cap_eq (T : Graph) {d : ℕ} {z : ℚ} (hd : 0 < d) (hz : 0 ≤ z) :
    (cap (T,d,z) : ℝ) = capped .complex T.G.Adj d z := by
  have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast hz
  have aux (i : ℕ) (hi : 0 < i) (h : i ≤ d) :
      (value (T,i,z) : ℝ) ≤ capped .complex T.G.Adj d z :=
    (value_eq T hi hz).trans_le (optimum_le_capped _ _ hz' hi h)
  have hn : 0 ≤ (value (T,d,z) : ℝ) := by
    unfold value
    positivity
  refine (running_le T z (hn.trans (aux d hd le_rfl)) aux).antisymm ?_
  refine capped_le hd fun i hi h => ?_
  change T.S i z ≤ _
  rw [← value_eq T hi hz]
  exact_mod_cast value_le_running T z hi h

end BoundaryDomains.FiniteTest
