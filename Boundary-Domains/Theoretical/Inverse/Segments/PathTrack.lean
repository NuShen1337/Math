import Statement.Inverse.Cubic.TubeData
import Theoretical.Inverse.Segments.StepError
import Theoretical.Inverse.Port.TubeIndex

/-! # Prefix masses and a uniform transport budget -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

variable (L : Table (Site n) d)

theorem mass_zero : mass L 0 = (L (port n)).rank := by simp [mass]

theorem mass_step (j : Fin n) :
    mass L (j.val+1) = mass L j.val + (L (left j)).rank + (L (right j)).rank := by
  have hh : (univ.filter (fun i : Fin n => i.val < j.val+1)) =
      insert j (univ.filter (fun i : Fin n => i.val < j.val)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [mass,mass,hh,sum_insert (by simp)]
  omega

theorem mass_end : mass L n = totalRank L := by
  have hh : univ.filter (fun i : Fin n => i.val < n) = univ :=
    filter_true_of_mem (fun i _ => i.isLt)
  rw [mass,hh,totalRank,Fintype.sum_sum_type,Fin.sum_univ_succ,sum_add_distrib]
  simp only [left,right,port,evenSite,oddSite]
  omega

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem penalty_pos (n : ℕ) : 0 < penalty n := by unfold penalty; positivity

theorem width_bound (hz : 0 ≤ z) (hw : z ≤ width n) :
    z ≤ 1/4 ∧ penalty n*z < 1 ∧ budget n z ≤ 1 := by
  rw [width,le_div_iff₀ (by positivity)] at hw
  have hh := mul_nonneg (Nat.cast_nonneg n) hz
  rw [penalty,budget]
  refine ⟨by linarith,?_,by linarith⟩
  rcases hz.eq_or_lt with he|he
  · rw [← he,mul_zero]; exact zero_lt_one
  linarith

theorem budget_mono (hz : 0 ≤ z) (hk : k ≤ n) : budget k z ≤ budget n z := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hk) (by norm_num)) hz

theorem budget_step (k : ℕ) (z : ℝ) : budget (k+1) z = budget k z + 6*z := by
  rw [budget,budget,Nat.cast_add,Nat.cast_one]
  ring

end BoundaryDomains.Cubic
