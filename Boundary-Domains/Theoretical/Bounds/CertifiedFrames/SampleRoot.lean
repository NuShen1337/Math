import Theoretical.Bounds.CertifiedFrames.SampleBudget

/-! # An integer square-root algorithm for the nonnegative real branch -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

variable {d r n j N : ℕ} {x y : ℝ} {a b : Sample}

theorem sqrt_bounds (z : ℚ) :
    let t : ℝ := Nat.sqrt ⌊z⌋₊
    t^2 ≤ max 0 (z:ℝ) ∧ (z:ℝ) < (t+1)^2 := by
  intro t
  have h : t^2 ≤ (⌊z⌋₊ : ℝ) := by unfold t; exact_mod_cast Nat.sqrt_le' ⌊z⌋₊
  constructor
  · refine h.trans ?_
    rcases le_total z 0 with he|he
    · rw [Nat.floor_of_nonpos he,Nat.cast_zero]
      exact le_max_left _ _
    refine le_max_of_le_right ?_
    exact_mod_cast Nat.floor_le he
  have hlt : ⌊z⌋₊ + 1 ≤ (Nat.sqrt ⌊z⌋₊+1)^2 := Nat.lt_succ_sqrt' _
  have hz : (z:ℝ) < (⌊z⌋₊:ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one z
  exact lt_of_lt_of_le hz (by unfold t; exact_mod_cast hlt)

theorem sqrt_interval {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : u^2 ≤ max 0 z) (h₂ : z < (u+1)^2) (h₃ : |z-v^2| ≤ 1) :
    |u-v| ≤ 2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h₃
  rw [abs_le]
  constructor
  · by_contra! h
    nlinarith [sq_nonneg (u+2-v)]
  have hh : u^2 ≤ v^2+1 := h₁.trans (max_le (by positivity) (by linarith))
  by_contra! h
  nlinarith [sq_nonneg (v+2-u)]

theorem sample_root (ha : Approximates a x) (hx : 0 ≤ x) :
    Approximates (positiveRoot a) (Real.sqrt x) := by
  intro n
  let k := 2*(n+1)
  let z := a (k^2) * (k:ℚ)^2
  let u : ℝ := Nat.sqrt ⌊z⌋₊
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  have h : |(z:ℝ)-((k:ℝ)*Real.sqrt x)^2| ≤ 1 := by
    have h₁ := ha (k^2)
    rw [tolerance_cast,Nat.cast_pow] at h₁
    unfold z
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,mul_pow (k:ℝ),Real.sq_sqrt hx,
      mul_comm ((k:ℝ)^2),← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (k:ℝ))]
    refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have hr : |u-(k:ℝ)*Real.sqrt x| ≤ 2 :=
    sqrt_interval (by dsimp [u]; positivity) (by positivity) (sqrt_bounds z).1
      (sqrt_bounds z).2 h
  change |(((Nat.sqrt ⌊z⌋₊ : ℚ) / k : ℚ) : ℝ) - Real.sqrt x| ≤ _
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,tolerance_cast]
  change |u / k - Real.sqrt x| ≤ _
  rw [div_sub' hk.ne',abs_div,abs_of_pos hk,div_le_iff₀ hk]
  refine hr.trans_eq ?_
  dsimp [k]
  push_cast
  field_simp

end BoundaryDomains.Bounds.FrameCode
