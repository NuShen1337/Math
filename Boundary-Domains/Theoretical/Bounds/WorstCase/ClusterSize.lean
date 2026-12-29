import Statement.Bounds.Geometry.WorstData

/-! # Choosing the number of clusters before the error window is given -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

theorem cluster_size (t : ℕ) (ht : 1 ≤ t) (hn : 2*t ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ t*k*(k-1) ≤ n ∧ Real.sqrt n ≤ (2*t:ℝ)*k := by
  let P := fun i : ℕ => t*i*(i-1) ≤ n
  have h₂ : P 2 := by simpa [P,mul_comm] using hn
  have h₂' : 2 ≤ n+1 := by omega
  let k := Nat.findGreatest P (n+1)
  have hk : 2 ≤ k := Nat.le_findGreatest h₂' h₂
  have hc : t*k*(k-1) ≤ n := Nat.findGreatest_spec h₂' h₂
  have hkn : k ≤ n := by
    exact le_trans (show k ≤ t*k*(k-1) by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_right k ht) (show 1 ≤ k-1 by omega)) hc
  have hu : n ≤ t*(k+1)*k := by
    by_contra! h
    have h' : P (k+1) := by simpa [P] using h.le
    have : k+1 ≤ k := Nat.le_findGreatest (by omega : k+1 ≤ n+1) h'
    omega
  refine ⟨k,hk,hc,?_⟩
  have h₁ : n ≤ (2*t*k)^2 := by
    calc
      _ ≤ t*(k+1)*k := hu
      _ ≤ t*(2*k)*k := by gcongr; omega
      _ = (2*t*k)*k := by ring
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left k (by omega))
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast h₁⟩

theorem scale_le (n : ℕ) (he : 0 ≤ ε) :
    0 ≤ scale n ε ∧ scale n ε ≤ Real.sqrt n ∧ scale n ε * ε ≤ 1 := by
  unfold scale
  split
  · next h => simp [h]
  · next hn =>
      have hp := lt_of_le_of_ne he (Ne.symm hn)
      exact ⟨by positivity,min_le_left _ _,(le_div_iff₀ hp).mp (min_le_right _ _)⟩

theorem scale_obstruction {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hk : 2 ≤ k) (hs : Real.sqrt n ≤ t*k) (he : 0 ≤ ε) :
    scale n ε / (t+a) ≤ (k:ℝ) / (1+(k-1:ℝ)*(a*ε)) := by
  obtain ⟨h₀,h₁,h₂⟩ := scale_le n he
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) ≤ k-1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hw := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (k-1:ℝ)*a by positivity)
  linarith [h₁.trans hs]

end BoundaryDomains.Bounds.Worst
