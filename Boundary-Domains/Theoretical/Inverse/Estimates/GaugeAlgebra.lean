import Theoretical.Inverse.Estimates.GaugeProduct

/-! # The constant in an error estimate and its dependence on the reference dimension -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Finset Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q : ℕ} {z δ L M : ℝ} {g : Kind} {X Y : Block ℂ m n}

theorem weight_add (d : ℕ) (g : Kind) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    weight g d z δ L + weight g d z δ M ≤ weight g d z δ (L+M) := by
  have h₀ : 0 ≤ fraction g z δ := by
    cases g <;> simp only [fraction] <;> first | exact hδ | positivity
  rw [weight,weight,weight,← add_mul,← mul_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by nlinarith : L^2+M^2 ≤ (L+M)^2) (by positivity)) h₀

theorem Estimate.add (h : Estimate g d z δ L X) (h' : Estimate g d z δ M Y)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hM : 0 ≤ M) : Estimate g d z δ (L+M) (X+Y) := by
  have hw := weight_add (z := z) d g hδ hL hM
  cases g with
  | rank =>
    have ht := Nat.cast_le (α := ℝ) |>.mpr (rank_add_bound X Y)
    rw [Nat.cast_add] at ht
    exact ht.trans ((add_le_add h h').trans hw)
  | frobenius =>
    simp only [Estimate,weight,fraction,mul_comm (d:ℝ),mul_assoc] at h h' ⊢
    exact hs_add_bound hL hM (by positivity) h h'
  | separate =>
    obtain ⟨R,hr,hr'⟩ := h
    obtain ⟨S,hs,hs'⟩ := h'
    have ht := Nat.cast_le (α := ℝ) |>.mpr (rank_add_bound R S)
    rw [Nat.cast_add] at ht
    refine ⟨R+S,?_,ht.trans ((add_le_add hr' hs').trans hw)⟩
    rw [show X+Y-(R+S) = (X-R)+(Y-S) by abel,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hr hs)

theorem Estimate.resize (h : Estimate g d z δ L X) (hδ : 0 ≤ δ)
    (h₁ : L*z ≤ M*z) (h₂ : (d:ℝ)*L^2 ≤ (p:ℝ)*M^2) : Estimate g p z δ M X := by
  have h₀ : 0 ≤ fraction g z δ := by
    cases g <;> simp only [fraction] <;> first | exact hδ | positivity
  have hw : weight g d z δ L ≤ weight g p z δ M := mul_le_mul_of_nonneg_right h₂ h₀
  cases g with
  | rank => exact le_trans h hw
  | frobenius => exact le_trans h hw
  | separate =>
    obtain ⟨R,hr,hr'⟩ := h
    exact ⟨R,hr.trans h₁,hr'.trans hw⟩

theorem Estimate.enlarge (h : Estimate g d z δ L X) (hδ : 0 ≤ δ) (hp : d ≤ p) :
    Estimate g p z δ L X := by
  exact h.resize hδ le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (sq_nonneg _))

theorem Estimate.smaller (h : Estimate g (11*d) z δ L X)
    (hδ : 0 ≤ δ) (hz : 0 ≤ z) (hL : 0 ≤ L) :
    Estimate g d z δ (Real.sqrt 11*L) X := by
  apply h.resize hδ
  · have h₁ : 1 ≤ Real.sqrt 11 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hL h₁) hz
  · rw [mul_pow,Real.sq_sqrt (by norm_num)]
    push_cast
    exact le_of_eq (by ring)

theorem scalar_rank (c : ℂ) (X : Block ℂ m n) : (c • X).rank ≤ X.rank := by
  by_cases h : c = 0
  · simp [h]
  · exact (rank_smul_of_mem_nonZeroDivisors X (mem_nonZeroDivisors_of_ne_zero h)).le

theorem Estimate.scale (h : Estimate g d z δ L X) (c : ℂ)
    (hδ : 0 ≤ δ) (hz : 0 ≤ z) (hL : 0 ≤ L) : Estimate g d z δ (max 1 ‖c‖*L) (c • X) := by
  have hc := le_mul_of_one_le_left hL (le_max_left (1:ℝ) ‖c‖)
  have hw := h.resize (p := d) hδ (mul_le_mul_of_nonneg_right hc hz)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hc 2) (Nat.cast_nonneg _))
  cases g with
  | rank => exact (Nat.cast_le.mpr (scalar_rank c X)).trans hw
  | frobenius =>
    rw [Estimate,hs_scalar]
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg ‖c‖)).trans
    unfold weight
    rw [mul_pow]
    calc
      _ = d * (‖c‖^2*L^2) * fraction .frobenius z δ := by ring
      _ ≤ _ := by unfold fraction; gcongr; exact le_max_right _ _
  | separate =>
    obtain ⟨R,hr,hr'⟩ := h
    refine ⟨c • R,?_,(Nat.cast_le.mpr (scalar_rank c R)).trans (hr'.trans ?_)⟩
    · rw [← smul_sub,norm_smul,mul_assoc]
      exact mul_le_mul (le_max_right _ _) hr (norm_nonneg _) (by positivity)
    · unfold weight fraction
      gcongr

end BoundaryDomains.Gauge
