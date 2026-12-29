import Theoretical.Foundations.FiniteTestCost.ScalarTrace

/-! # Value and cost of integral and Boolean accumulators -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem value_addAll (x : Fin n → GaussianInt) : (addAll x).result = ∑ i, x i := by
  induction n with
  | zero => simp [addAll,store]
  | succ n ih =>
    rw [addAll,Fin.sum_univ_castSucc]
    exact congrArg (· + x (Fin.last n)) (ih _)

theorem count_addAll (x : Fin n → GaussianInt) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, ‖(x i:ℂ)‖ ≤ u) : Budget (addAll x) (n+1) (n*u) := by
  induction n with
  | zero => rw [addAll]; exact store_bound (by simp)
  | succ n ih =>
    let y (i : Fin n) := x i.castSucc
    have hb := ih y (fun i => h _)
    have hv : ‖((addAll y).result:ℂ)‖ ≤ n*u := by
      rw [value_addAll,map_sum]
      exact (norm_sum_le _ _).trans ((sum_le_sum (s := univ)
        fun i _ => h i.castSucc).trans_eq (by simp))
    rw [addAll,Nat.cast_succ,add_mul,one_mul]
    apply (hb.widen le_rfl (le_add_of_nonneg_right hu)).next
    apply store_bound
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add hv (h _))

theorem count_andAll (x : Fin n → Bool) (u : ℝ) : Budget (andAll x) (n+1) u := by
  induction n with
  | zero => exact bit_bound _ _
  | succ n ih => rw [andAll];exact (ih _).next (bit_bound _ _)

theorem value_andAll (x : Fin n → Bool) : (andAll x).result = true ↔ ∀ i, x i = true := by
  induction n with
  | zero => simp [andAll,bit]
  | succ n ih =>
    simp only [andAll,Trace.next,bit,Bool.and_eq_true,ih]
    exact ⟨fun h i => Fin.lastCases h.2 h.1 i,
      fun h => ⟨fun i => h i.castSucc,h (Fin.last n)⟩⟩

end BoundaryDomains.FiniteVerify
