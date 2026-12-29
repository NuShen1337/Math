import Statement.Bounds.AnchorLength.LengthData

/-! # Two scalar implications between squared and relative length tolerances -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ} {A : Chart V B}

variable {x y a : ℝ}

theorem length_to_square (ha : a ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (1:ℝ) (Φ^2))
    (hy : y ∈ Set.Icc ((1-a)*Real.sqrt x) ((1+a)*Real.sqrt x)) :
    |y^2-x| ≤ 3*Φ^2*a := by
  obtain ⟨ha₀,ha₁⟩ := ha
  obtain ⟨hx₀,hx₁⟩ := hx
  obtain ⟨hy₀,hy₁⟩ := hy
  have hz : 0 ≤ x := zero_le_one.trans hx₀
  have hh : 0 ≤ 1-a := sub_nonneg.mpr ha₁
  have h₀ := pow_le_pow_left₀ (mul_nonneg hh (Real.sqrt_nonneg x)) hy₀ 2
  have h₁ := pow_le_pow_left₀ ((mul_nonneg hh (Real.sqrt_nonneg x)).trans hy₀) hy₁ 2
  rw [mul_pow,Real.sq_sqrt hz] at h₀ h₁
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx₁ ha₀,mul_nonneg ha₀ hz,mul_nonneg (sq_nonneg a) hz]
  · nlinarith [mul_le_mul_of_nonneg_right (show a^2 ≤ a by nlinarith) hz,
      mul_le_mul_of_nonneg_left hx₁ ha₀]

theorem square_to_length (ha : a ∈ Set.Icc (0:ℝ) 1) (hx : 1 ≤ x) (hy : 0 ≤ y)
    (he : |y^2-x| ≤ a) :
    y ∈ Set.Icc ((1-a)*Real.sqrt x) ((1+a)*Real.sqrt x) := by
  obtain ⟨ha₀,ha₁⟩ := ha
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hz : 0 ≤ x := zero_le_one.trans hx
  have hx' := mul_le_mul_of_nonneg_left hx ha₀
  constructor
  · apply le_of_sq_le_sq _ hy
    rw [mul_pow,Real.sq_sqrt hz]
    nlinarith [mul_le_mul_of_nonneg_right (show a^2 ≤ a by nlinarith) hz]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hz]
    nlinarith [mul_nonneg (sq_nonneg a) hz]

end BoundaryDomains.Bounds.Anchor
