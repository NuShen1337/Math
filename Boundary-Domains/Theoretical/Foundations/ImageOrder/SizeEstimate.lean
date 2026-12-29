import Theoretical.Foundations.ImageOrder.GeometricWindow

/-! # A logarithmic bound on the physical order of the regular representation witness -/

noncomputable section
namespace BoundaryDomains.RootTable

open Real

variable {p d q m : ℕ} {z K : ℝ}

theorem logarithmic_cost (hd : 0 < d) (hm : 0 < m) (hmq : m ≤ q)
    (h : d*m ≤ q^(36*m^2)) (hz : 0 < z) (hz' : z ≤ 1/2)
    (hK : 1 ≤ K) (hb : (q:ℝ) ≤ K/z) :
    log (↑(11*d:ℕ) : ℝ) ≤
      (log 11/log 2 + 36*K^2*(log K/log 2 + 1)) * (1/z^2 * log (2/z)) := by
  have hq : 0 < q := hm.trans_le hmq
  have hK0 : 0 < K := by linarith
  have hlog : log 2 ≤ log (2/z) := log_le_log (by norm_num)
    ((le_div_iff₀ hz).mpr (by linarith))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ratio (x : ℝ) (hx : 0 ≤ x) : x ≤ x/log 2 * log (2/z) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left hlog hx
  have hk : 0 ≤ log K := log_nonneg hK
  have h11 : 0 ≤ log 11 := log_nonneg (by norm_num)
  have hqlog : log (q:ℝ) ≤ (log K/log 2 + 1)*log (2/z) := by
    have h₁ := log_le_log (by positivity) hb
    rw [log_div hK0.ne' hz.ne'] at h₁
    have h₂ : log (1/z) ≤ log (2/z) := log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by norm_num) hz.le)
    rw [log_div one_ne_zero hz.ne',log_one] at h₂
    linarith [ratio _ hk]
  have hratio : (m:ℝ)^2 ≤ (K/z)^2 :=
    pow_le_pow_left₀ (by positivity) ((show (m:ℝ) ≤ q by exact_mod_cast hmq).trans hb) _
  have hd' : (d:ℝ) ≤ (q:ℝ)^(36*m^2) := by
    exact_mod_cast (Nat.le_mul_of_pos_right d hm).trans h
  have he := log_le_log (by positivity) hd'
  rw [log_pow] at he
  push_cast at he
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  calc
    log 11 + log (d:ℝ) ≤ (log 11/log 2) * (1/z^2 * log (2/z)) +
        36*(K/z)^2*((log K/log 2 + 1)*log (2/z)) := by
      apply add_le_add
      · have h : 1 ≤ 1/z^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
        refine (ratio _ h11).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact le_mul_of_one_le_left (h2.le.trans hlog) h
      · exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num))
          hqlog (log_natCast_nonneg _) (by positivity))
    _ = _ := by ring

end BoundaryDomains.RootTable
