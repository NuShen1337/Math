import Statement.Inverse.Construction.Definitions
import Mathlib.NumberTheory.Real.Irrational

/-! # No denominator works uniformly over irrational thresholds -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem no_common_denominator (P : Table V d) (hd : 0 < d) (hq : 0 < q) :
    ∃ x ε : ℝ, Irrational x ∧ 0 < ε ∧ (d:ℝ)*((q:ℝ)*ε) < 1 ∧
      x-ε ≤ score P ∧ score P < x := by
  have hp : 0 < (d:ℝ)*q := by positivity
  obtain ⟨x,hx,ha,hb⟩ := exists_irrational_btwn
    (show score P < score P + 1/((d:ℝ)*q) from lt_add_of_pos_right _ (by positivity))
  refine ⟨x,x-score P,hx,sub_pos.mpr ha,?_,by linarith,ha⟩
  rw [← mul_assoc,mul_comm,← lt_div_iff₀ hp]
  linarith

end BoundaryDomains.Joint
