import Statement.Foundations.Resources.GridBudget

/-! # Converting the two denominator bounds to bit costs -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

open Real

theorem log_bits (hb : 0 < b) :
    (bits b:ℝ)*log 2 ≤ log (b:ℝ) + log 2 ∧ log (b:ℝ) ≤ (bits b:ℝ)*log 2 := by
  have hi : (2:ℝ)^(Nat.log 2 b) ≤ b := by exact_mod_cast Nat.pow_log_le_self 2 hb.ne'
  have ho : (b:ℝ) ≤ (2:ℝ)^(bits b) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le
  have h₁ := log_le_log (by positivity) hi
  have h₂ := log_le_log (by positivity) ho
  rw [log_pow] at h₁ h₂
  refine ⟨?_,h₂⟩
  simp only [bits,Nat.cast_add,Nat.cast_one]
  linarith

theorem mesh_bound (hd : 0 < d) (hz : 0 < z) (ht : z ≤ 1/2) :
    (2:ℝ)*grid d z ≤ 18*d*(1/z) := by
  have h₁ : (1:ℝ) ≤ (d:ℝ)/z := by
    rw [le_div_iff₀ hz,one_mul]
    exact (by linarith : z ≤ 1).trans (by exact_mod_cast hd)
  have h₂ : (grid d z:ℝ) < 8*d/z + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [show (8:ℝ)*d/z = 8*(d/z) by ring] at h₂
  rw [show (18:ℝ)*d*(1/z) = 18*(d/z) by ring]
  linarith

theorem bit_bounds (hd : 0 < d) (hz : 0 < z) (ht : z ≤ 1/2)
    (hb : ⌈1/z⌉₊ ≤ b) (hu : b ≤ budget n d z) :
    log (1/z) ≤ log 2*(bits b:ℝ) ∧
    (bits b:ℝ) ≤ ((2*n*d*(log (18*d)/log 2 + 1) + 1)/log 2)*log (1/z) := by
  have h₁ := Nat.ceil_le.mp hb
  have hb' : 0 < b := by exact_mod_cast (show 0 < (b:ℝ) from lt_of_lt_of_le (by positivity) h₁)
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hx : log 2 ≤ log (1/z) := log_le_log (by norm_num)
    ((le_div_iff₀ hz).mpr (by linarith))
  have ha : 0 ≤ log (18*d) := log_nonneg (by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  have hf : log (18*d) ≤ log (18*d)/log 2 * log (1/z) := by
    simpa only [div_mul_cancel₀ _ h₂.ne'] using
      (mul_le_mul_of_nonneg_left hx (div_nonneg ha h₂.le))
  have hv : (b:ℝ) ≤ (18*(d:ℝ)*(1/z))^(2*n*d) := by
    have h₀ : (b:ℝ) ≤ (2*(grid d z:ℝ))^(2*n*d) := by unfold budget at hu;exact_mod_cast hu
    exact h₀.trans (pow_le_pow_left₀ (by positivity) (mesh_bound hd hz ht) _)
  have hw := log_le_log (by positivity) hv
  rw [log_pow, log_mul (by positivity) (by positivity)] at hw
  push_cast at hw
  refine ⟨(log_le_log (by positivity) h₁).trans ((log_bits hb').2.trans_eq (mul_comm _ _)),?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
  linarith only [(log_bits hb').1,hw,hx,mul_le_mul_of_nonneg_left hf
    (by positivity : (0:ℝ) ≤ 2*n*d)]

end BoundaryDomains.GridCost
