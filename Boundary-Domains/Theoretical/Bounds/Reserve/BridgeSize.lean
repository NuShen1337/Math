import Statement.Bounds.Bridge.ReserveData

/-! # A common clique size and the two reserve inequalities -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem height_bounds (hΦ : 1 < Φ) :
    0 < height Φ ∧ height Φ ≤ 1/2 ∧ 2 * height Φ ≤ Φ^2-1 := by
  unfold height
  have h₁ : 0 < Φ^2-1 := by nlinarith
  exact ⟨by positivity,by linarith [min_le_left (1:ℝ) (Φ^2-1)],
    by linarith [min_le_right (1:ℝ) (Φ^2-1)]⟩

theorem width_bounds (hΦ : 1 < Φ) :
    1 < width Φ ∧ 1 / ((width Φ:ℝ)-1) ≤ height Φ := by
  have hh := (height_bounds hΦ).1
  have hn : 0 < ⌈1 / height Φ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  refine ⟨by unfold width; omega,?_⟩
  have he : (width Φ:ℝ)-1 = (⌈1 / height Φ⌉₊:ℝ) := by simp [width]
  rw [he,div_le_iff₀ (by exact_mod_cast hn)]
  rw [mul_comm]
  exact (div_le_iff₀ hh).mp (Nat.le_ceil _)

theorem reserve_pos (hp : 0 < p) : 0 < reserve p := by
  unfold reserve
  positivity

theorem reserve_small (hp : 1 < p) (hph : 1 / ((p:ℝ)-1) ≤ h) :
    2 * reserve p ≤ h ∧ reserve p ≤ 1/2 := by
  have h₀ : (1:ℝ) < p := by exact_mod_cast hp
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  unfold reserve
  constructor
  · apply le_trans _ hph
    field_simp
    linarith
  · field_simp
    linarith

end BoundaryDomains.Bounds.Bridge
