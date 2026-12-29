import Theoretical.Foundations.OrbitResidual.ShiftLines
import Theoretical.Foundations.OrbitResidual.CountBound
import Theoretical.Foundations.Corners.ResidualVertex

/-! # The cyclic test has minimum one over the period in the whole stated window -/

noncomputable section
namespace BoundaryDomains.CyclicCost

open Matrix Finset Residual Correction
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {s d : ℕ} {z : ℝ}

theorem minimum_reading (hs : 0 < s) (hz : 0 ≤ z) (h : z < 1/((s:ℝ)+1)) :
    IsLeast (readings s z) (1/(s:ℝ)) := by
  let : NeZero s := ⟨hs.ne'⟩
  have h₁ : ((s:ℝ)+1)*z < 1 := (mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity)).mp h)
  have h₂ : z < 1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  constructor
  · refine ⟨s,hs,step s,reflect (1-line (0:Fin s)),step_unitary _,
      reflect_unitary (complement (line_proj _)),?_⟩
    rw [residual_zero,badCount_zero (A := (0:Square s)) (by simpa using hz),half_reflect,sub_sub_cancel,
      (line_proj _).badCount hz h₂,line_rank,add_zero,Nat.cast_one]
  · rintro _ ⟨d,hd,U,V,hu,_,rfl⟩
    have he := cover_count U V hu hd hz h₁
    have h' := Nat.le_mul_of_pos_left (badCount (residual s U V) z) hs
    have hi : d ≤ (badCount (half V) z + badCount (residual s U V) z)*s := by
      rw [mul_comm,mul_add]
      omega
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hi

end BoundaryDomains.CyclicCost
