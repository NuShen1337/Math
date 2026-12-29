import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The first extension degree clearing a prescribed angular tolerance -/

noncomputable section
namespace BoundaryDomains.RootTable

open Real

variable {p d q m : ℕ} {z K : ℝ}

theorem first_extension (hp : 1 < p) (hz : 0 < z) (hz' : z ≤ 1) :
    ∃ j : ℕ, 0 < j ∧ 20*π/z < (↑(p^j-1 : ℕ) : ℝ) ∧
      (∀ i < j, (↑(p^i-1 : ℕ) : ℝ) ≤ 20*π/z) ∧
      (↑(p^j : ℕ) : ℝ) ≤ (p:ℝ)*(20*π+1)/z := by
  have hpow (i : ℕ) : 1 ≤ p^i := Nat.succ_le_of_lt (pow_pos (by omega) _)
  obtain ⟨n,hn⟩ := exists_nat_gt (20*π/z)
  have hex : ∃ j : ℕ, 20*π/z < (↑(p^j-1 : ℕ) : ℝ) := by
    refine ⟨n+1,hn.trans_le ?_⟩
    exact_mod_cast (show n ≤ p^(n+1)-1 from by
      have := Nat.lt_pow_self (n:=n+1) (a:=p) hp
      omega)
  let j := Nat.find hex
  have hj : 20*π/z < (↑(p^j-1 : ℕ) : ℝ) := Nat.find_spec hex
  have hm (i) (hi : i < j) : (↑(p^i-1 : ℕ) : ℝ) ≤ 20*π/z :=
    le_of_not_gt (Nat.find_min hex hi)
  have hj0 : 0 < j := by
    by_contra! h
    have : j = 0 := by omega
    rw [this,pow_zero,Nat.sub_self,Nat.cast_zero] at hj
    exact (show 0 < 20*π/z by positivity).not_gt hj
  refine ⟨j,hj0,hj,hm,?_⟩
  have h₁ := hm (j-1) (by omega)
  rw [Nat.cast_sub (hpow _),Nat.cast_one] at h₁
  have h₂ := (le_div_iff₀ hz).mp h₁
  have h₃ : (↑(p^(j-1) : ℕ) : ℝ)*z ≤ 20*π+1 := by linarith
  rw [show p^j = p*p^(j-1) from by rw [← pow_succ',Nat.sub_add_cancel hj0],Nat.cast_mul,
    le_div_iff₀ hz,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

theorem angular_margin (hz : 0 < z) (h : 20*π/z < (m:ℝ)) :
    10*π/(m:ℝ) < z/2 := by
  have hm : (0:ℝ) < m := (show 0 < 20*π/z by positivity).trans h
  rw [div_lt_iff₀ hm]
  linarith [(div_lt_iff₀ hz).mp h]

end BoundaryDomains.RootTable
