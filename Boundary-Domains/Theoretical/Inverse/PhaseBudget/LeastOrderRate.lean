import Theoretical.Inverse.PhaseBudget.OrderEscape
import Theoretical.Inverse.PhaseBudget.RateScaling

/-! # Passing from a single upper witness to the least physical order -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem physical_log (hz : 0 < z) (hu : 1 < log (1/z))
    (hC : 0 < C) (hd : 0 < d) (hh : log (d:ℝ) ≤ C * rate (z/2)) :
    log (((11*d+11*d:ℕ):ℝ)) ≤ (log 22+8*C) * rate z := by
  rw [show 11*d+11*d = 22*d by omega,Nat.cast_mul,Nat.cast_ofNat,
    log_mul (by norm_num) (by positivity),add_mul]
  have ht : 0 ≤ log 22 := log_nonneg (by norm_num)
  refine add_le_add (le_mul_of_one_le_right ht (rate_at_least hu)) ?_
  nlinarith [mul_le_mul_of_nonneg_left (rate_half hz hu) hC.le]

theorem minimum_rate (hδ : 0 < δ) (hC : 0 < C)
    (hw : ∀ z, 0 < z → z ≤ δ → IsGreatest (spectrum F E z) q)
    (hb : ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, log (d:ℝ) ≤ C * rate z ∧ Reaches F E z q d) :
    (fun z => log (leastOrder F E q z : ℝ)) =O[𝓝[>] 0] rate := by
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [small_windows hδ,hb] with z hz h
  obtain ⟨d,hd,he⟩ := h
  have hu := hw z hz.1 hz.2
  have hm : 0 < leastOrder F E q z := (least_order_spec hu hz.1.le).2.1.1
  have hn := witness_above_min hu hz.1.le he
  rw [Real.norm_eq_abs,abs_of_nonneg (log_natCast_nonneg _),Real.norm_eq_abs]
  exact (log_le_log (by positivity) (Nat.cast_le.mpr hn)).trans
    (hd.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le))

end BoundaryDomains.Phase
