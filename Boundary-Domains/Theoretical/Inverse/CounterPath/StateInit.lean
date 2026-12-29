import Statement.Inverse.CounterPath.StateTuple
import Theoretical.Inverse.Counter.CounterValue
import Theoretical.Inverse.Counter.RealEntry

/-! # The inverse at a nonzero counter has a bounded rational witness -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

theorem slack_le (n : ℕ) : 0 ≤ slackValue n ∧ slackValue n ≤ 1 := by
  rw [slackValue]
  split
  · norm_num
  · rename_i h
    have he := dyad_small h
    exact ⟨div_nonneg (by norm_num) (by linarith),(div_le_iff₀ (by linarith)).mpr (by linarith)⟩

theorem slack_eq (h : n ≠ 0) : (1-dyad n)*slackValue n=1/2 := by
  have hx := dyad_small h
  simp only [slackValue,h,↓reduceIte]
  exact mul_div_cancel₀ _ (by linarith)

omit [StarRing R] in
theorem flag_real (n : ℕ) : scalar (R:=R) (lamp (bit n)) * (1-scalar (dyad n)) = 0 := by
  by_cases h : n=0
  · rw [h,dyad_zero,scalar_one,sub_self,mul_zero]
  · simp only [lamp,bit,h,decide_false,Bool.false_eq_true,↓reduceIte,scalar_zero,zero_mul]

omit [StarRing R] in
theorem flag_aux (n : ℕ) :
    (1-scalar (R:=R) (lamp (bit n))) *
      ((1-scalar (dyad n))*scalar (slackValue n)-scalar (1/2)) = 0 := by
  by_cases h : n=0
  · rw [h,show lamp (bit 0)=1 from rfl,scalar_one,sub_self,zero_mul]
  · rw [← scalar_one,← scalar_sub,← scalar_sub,← scalar_mul,slack_eq h,sub_self,mul_zero]

end BoundaryDomains.Controller
