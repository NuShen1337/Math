import Statement.Inverse.Comparison.SupportCutData

/-! # One numerator for the cut, the other for the support -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

theorem slot_rounding {s t ε : ℝ} {b : ℕ} (ht : 0 ≤ t) (hs : t ≤ s)
    (hb : s ≤ b) (he : 0 < ε) (hc : s < t + ε/2) (hk : 2/ε < (k:ℝ)) :
    let l := ⌊(k:ℝ)*t⌋₊
    let u := ⌈(k:ℝ)*s⌉₊
    0 < k ∧ l ≤ u ∧ u ≤ b*k ∧ (l:ℝ) ≤ (k:ℝ)*t ∧ (k:ℝ)*s ≤ u ∧
    s-ε < (l:ℝ)/k ∧ (l:ℝ)/k ≤ s ∧ s ≤ (u:ℝ)/k ∧ (u:ℝ)/k < s+ε := by
  intro l u
  have hkp : 0 < (k:ℝ) := (by positivity : (0:ℝ) < 2/ε).trans hk
  have h2 := (div_lt_iff₀ he).mp hk
  have hl : (l:ℝ) ≤ k*t := Nat.floor_le (mul_nonneg hkp.le ht)
  have hu : (k:ℝ)*s ≤ u := Nat.le_ceil _
  have hsu := mul_le_mul_of_nonneg_left hs hkp.le
  refine ⟨by exact_mod_cast hkp,?_,?_,hl,hu,?_,?_,?_,?_⟩
  · exact_mod_cast hl.trans (hsu.trans hu)
  · apply Nat.ceil_le.mpr
    push_cast
    rw [mul_comm (b:ℝ)]
    exact mul_le_mul_of_nonneg_left hb hkp.le
  · apply (lt_div_iff₀ hkp).mpr
    have ha : (k:ℝ)*t < l+1 := Nat.lt_floor_add_one _
    linarith [mul_lt_mul_of_pos_left hc hkp]
  · rw [div_le_iff₀ hkp,mul_comm s]
    exact hl.trans hsu
  · rw [le_div_iff₀ hkp,mul_comm s]
    exact hu
  · apply (div_lt_iff₀ hkp).mpr
    have ha : (u:ℝ) < k*s+1 := Nat.ceil_lt_add_one (mul_nonneg hkp.le (ht.trans hs))
    linarith

end BoundaryDomains.RankRing
