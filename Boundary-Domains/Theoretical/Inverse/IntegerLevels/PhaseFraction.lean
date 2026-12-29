import Theoretical.Inverse.IntegerLevels.HeightStall

/-! # The exact rounding errors at and between levels -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

variable {i j : ℕ}

theorem parent_rounding (hi : 0 < i) (hu : i ≤ d) (j : ℕ) :
    0 ≤ fraction d i j-fraction d ((i+1)/2) (j+1) ∧
    fraction d i j-fraction d ((i+1)/2) (j+1) ≤ 2*2^j/(d:ℝ) := by
  have hd : (0:ℝ) < d := by exact_mod_cast hi.trans_le hu
  obtain ⟨_,_,hl,hk⟩ := parent_position hi
  have h₁ : (i:ℝ) ≤ 2*(((i+1)/2:ℕ):ℝ) := by exact_mod_cast hl
  have h₂ : (2:ℝ)*(((i+1)/2:ℕ):ℝ) ≤ i+1 := by exact_mod_cast hk
  have hn : 0 ≤ (2:ℝ)^j := by positivity
  unfold fraction
  rw [pow_succ]
  constructor <;> field_simp <;>
    linarith only [mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left h₂ hn]

theorem stall_rounding (hi : 0 < i) (hu : i ≤ d)
    (he : height d ((i+1)/2) = height d i) :
    fraction d i (height d i) ≤ 2*2^(height d i)/(d:ℝ) ∧
    1 - fraction d ((i+1)/2) (height d i) ≤ 2^(height d i)/(d:ℝ) := by
  have hd : (0:ℝ) < d := by exact_mod_cast hi.trans_le hu
  obtain ⟨hp,hq,_,hk⟩ := parent_position hi
  have hh := (height_bounds hp (hq.trans hu)).2
  rw [he,pow_succ,mul_assoc] at hh
  have hl := (height_bounds hi hu).1
  let j := height d i
  have h₁ : (2:ℝ)^j * i ≤ d := by exact_mod_cast hl
  have h₂ : (d:ℝ) < 2^j * (2*(((i+1)/2:ℕ):ℝ)) := by exact_mod_cast hh
  have h₃ : (2:ℝ)*(((i+1)/2:ℕ):ℝ) ≤ i+1 := by exact_mod_cast hk
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 2^j)
  unfold fraction
  change 2 - 2*2^j*i/(d:ℝ) ≤ 2*2^j/d ∧
    1-(2-2*2^j*(((i+1)/2:ℕ):ℝ)/d) ≤ 2^j/d
  constructor <;> field_simp <;> linarith only [h₁,h₂,h₄]

end BoundaryDomains.Clock.Curve
