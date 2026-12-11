module

public import Paper.CDFArithmetic
import all Statement.OriginalScalar
import all Init.Data.Range.Basic
import all Init.Data.Rat.Basic
import all Init.Data.Nat.Sqrt.Basic

@[expose] public section
namespace NuSeal.OriginalScalar.CDF
open Real

/-- Common dyadic enclosure, with a margin for the native outward square roots. -/
private abbrev central : ℕ := 1354706781612184098171568771167162525150392994611311846266624008304204137492045134246567656726457973742799703821625076190434642311005970523138608897710805837426116217637660941272315137876320926627900875709765358074728931507156262528891860182606602027644214625490134150516065223420942928805990517560853224002778674008759146685969549
private def left : ℚ := (central-1:ℕ)/(2:ℚ)^1098
private def right : ℚ := (central+2:ℕ)/(2:ℚ)^1098
private def piLo : ℚ := 16*(atanBounds 5 256).1-4*(atanBounds 239 256).2
private def piHi : ℚ := 16*(atanBounds 5 256).2-4*(atanBounds 239 256).1

private theorem pi_interval : (piLo : ℝ) ≤ π ∧ π ≤ (piHi : ℝ) := by
  have a := atan_encloses 5 256 (by decide)
  have b := atan_encloses 239 256 (by decide)
  dsimp only [piLo,piHi]; push_cast
  norm_num only [Nat.cast_ofNat] at a b
  constructor <;> linarith only [four_mul_arctan_inv_5_sub_arctan_inv_239,a.1,a.2,b.1,b.2]

set_option maxRecDepth 16384 in
private theorem brackets : 2*piHi*left^2 ≤ 1 ∧ 1 ≤ 2*piLo*right^2 := by decide +kernel

private theorem exact_bracket : (left:ℝ) ≤ (√(2*π))⁻¹ ∧ (√(2*π))⁻¹ ≤ (right:ℝ) := by
  have l : (0:ℝ) ≤ left := by exact_mod_cast (show (0:ℚ) ≤ left by decide +kernel)
  have r : (0:ℝ) ≤ right := by exact_mod_cast (show (0:ℚ) ≤ right by decide +kernel)
  have root : 0 < √(2*π) := sqrt_pos.mpr (by positivity)
  have sq := sq_sqrt (show 0 ≤ 2*π by positivity)
  have small : 2*(piHi:ℝ)*(left:ℝ)^2 ≤ 1 := by exact_mod_cast brackets.1
  have big : 1 ≤ 2*(piLo:ℝ)*(right:ℝ)^2 := by exact_mod_cast brackets.2
  have h₀ := mul_le_mul_of_nonneg_right pi_interval.2 (sq_nonneg (left:ℝ))
  have h₁ := mul_le_mul_of_nonneg_right pi_interval.1 (sq_nonneg (right:ℝ))
  constructor
  · rw [← one_div,le_div_iff₀ root]
    apply (sq_le_sq₀ (mul_nonneg l root.le) zero_le_one).mp
    rw [mul_pow,sq]; nlinarith only [small,h₀]
  · rw [← one_div,div_le_iff₀ root]
    apply (sq_le_sq₀ zero_le_one (mul_nonneg r root.le)).mp
    rw [mul_pow,sq]; nlinarith only [big,h₁]

set_option maxRecDepth 16384 in
private theorem actual_bracket (s : ℕ) (lo : 1102 ≤ s) (hi : s ≤ 1107) :
    left ≤ (normalizer s).1 ∧ (normalizer s).1 ≤ right ∧
    left ≤ (normalizer s).2 ∧ (normalizer s).2 ≤ right := by
  interval_cases s <;> decide +kernel

set_option exponentiation.threshold 2048 in
/-- Both endpoints used at error-word precision are within three units of the 1098-bit mesh. -/
theorem normalizer_accuracy (s : ℕ) (lo : 1102 ≤ s) (hi : s ≤ 1107) :
    |((normalizer s).1:ℝ) - (√(2*π))⁻¹| ≤ 3/(2:ℝ)^1098 ∧
    |((normalizer s).2:ℝ) - (√(2*π))⁻¹| ≤ 3/(2:ℝ)^1098 := by
  have width : (right:ℝ) - left = 3/(2:ℝ)^1098 := by
    have h : right-left=3/(2:ℚ)^1098 := by decide +kernel
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using congrArg (fun u : ℚ => (u:ℝ)) h
  have ⟨a,b,c,d⟩ := actual_bracket s lo hi
  have A : (left:ℝ) ≤ (normalizer s).1 := by exact_mod_cast a
  have B : ((normalizer s).1:ℝ) ≤ right := by exact_mod_cast b
  have C : (left:ℝ) ≤ (normalizer s).2 := by exact_mod_cast c
  have D : ((normalizer s).2:ℝ) ≤ right := by exact_mod_cast d
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [width,A,B,C,D,exact_bracket.1,exact_bracket.2]

end NuSeal.OriginalScalar.CDF
