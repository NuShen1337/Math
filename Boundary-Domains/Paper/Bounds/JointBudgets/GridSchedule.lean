import Statement.Bounds.JointBudgets.MeshBound
import Paper.Bounds.RankPatterns.OrderIsolation
import Theoretical.Foundations.Denominators.CommonBudget
import Paper.Foundations.Resources.Limits

/-! # Charging both the physical order and the mesh denominator -/

noncomputable section
namespace BoundaryDomains.Bounds.JointBudget

open Filter Topology GridCost Patterns
open scoped ENat Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
  {d n B M : ℕ} {η z τ : ℝ} {P : Table V d}

theorem allowance_eq (n d : ℕ) (η : ℝ) :
    allowance n d η = budget n d (η/2) := by
  rw [allowance,budget,grid,div_div_eq_mul_div]
  ring_nf

theorem rounded_allowed (hp : Fits .real E z P) (hd : 0 < d) (hM : d ≤ M)
    (hη : 0 < η) (ht : η ≤ 1) (hb : allowance (Fintype.card V) M η ≤ B) :
    score P ≤ budgetValue E M B (z+η) := by
  rw [allowance_eq] at hb
  obtain ⟨b,hle,Q,hQ,hc,hq,_⟩ := simultaneous_grid hd (half_pos hη) (by linarith) hp
  have hB : b ≤ B := hle.trans ((budget_mono_order hd (half_pos hη) hM).trans hb)
  rw [← grid_score hq]
  exact (hQ.widen (by linarith : z+η/2 ≤ z+η)).le_budget hd
    (ENat.natCast_le_natCast.mpr hM) (ENat.natCast_le_natCast.mpr hB) hc

theorem joint_upper (E : V → V → Prop) (B : ℕ) (hz : 0 ≤ z) (hM : 0 < M) :
    budgetValue E M B z ≤ capped .real E M z := by
  have hn := (score_nonneg _).trans (((fits_zero .real E M hz).le_optimum).trans
    (optimum_le_capped _ _ hz hM le_rfl))
  refine budget_le hn ?_
  intro d hd hm b _ P hP _
  have hr : Fits .real E z P := by
    apply hP.extend
    rintro _ ⟨a,rfl⟩
    simp [Coeff.admits]
  exact hr.le_optimum.trans (optimum_le_capped _ _ hz hd (ENat.natCast_le_natCast.mp hm))

theorem middle_value (hM : 0 < M) (hz : 0 < z) (ht : z ≤ 1)
    (hi : ∀ d ≤ M, feasible .real E d z = feasible .real E d 0)
    (hb : allowance (Fintype.card V) M z ≤ B) :
    budgetValue E M B z = capped .real E M 0 := by
  apply le_antisymm
  · refine (joint_upper E B hz.le hM).trans (capped_le hM ?_)
    intro d hd h
    rw [value_of_isolation hz.le (hi d h)]
    exact optimum_le_capped _ _ le_rfl hd h
  · refine capped_le hM ?_
    intro d hd h
    obtain ⟨Q,hQ,hq⟩ := optimum_attained .real E d (show (0:ℝ) ≤ 0 from le_rfl)
    rw [← hq]
    simpa only [zero_add] using rounded_allowed hQ hd h hz ht hb

end BoundaryDomains.Bounds.JointBudget
