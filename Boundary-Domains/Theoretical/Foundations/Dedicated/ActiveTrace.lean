import Statement.Foundations.Dedicated.ActiveSlot
import Theoretical.Foundations.GamePerfect.TransposedAnswers
import Theoretical.Foundations.Corners.ResidualVertex

/-! # The two complementary outcomes and their normalized trace -/

noncomputable section
namespace BoundaryDomains.Dedicated

open Matrix Finset
open scoped Matrix Classical

variable {V : Type} {d k : ℕ} {P : Table V d}
variable {E : V → V → Prop}

theorem pair_complete {A : Square d} (hp : IsProjection A) :
    IsProjection A ∧ IsProjection (1-A) ∧ A*(1-A) = 0 ∧ A+(1-A) = 1 ∧
    IsProjection Aᵀ ∧ IsProjection (1-Aᵀ) ∧ Aᵀ*(1-Aᵀ) = 0 ∧ Aᵀ+(1-Aᵀ) = 1 := by
  have ht := Saturation.transpose_projection hp
  exact ⟨hp,Residual.complement hp,by rw [mul_sub,mul_one,hp.idem,sub_self],by abel,
    ht,Residual.complement ht,by rw [mul_sub,mul_one,ht.idem,sub_self],by abel⟩

theorem joint_trace {A B : Square d} (hp : IsProjection A) (hq : IsProjection B) :
    joint A B = (A*B).trace.re/d := by
  rw [joint,Matrix.mul_one,transpose_transpose,Bounds.overlap hp hq,
    Saturation.pair_as_trace hp,Bounds.projection_energy (projection_one _),rank_one,Fintype.card_fin]

theorem bonus_pair (ha : ∀ x y, E x y → ¬ E y x)
    (hp : ∀ v, IsProjection (P v)) (u v : V) :
    bonus (k:=k) E P (.inl u) (.inl v) =
      ((if u = v then ((P u).rank:ℝ) else 0) -
      (if E u v then (P u * P v).trace.re else 0) -
      (if E v u then (P v * P u).trace.re else 0)) / d := by
  rw [bonus,joint_trace (hp _) (hp _),Matrix.trace_mul_comm (P v)]
  by_cases h : u = v
  · subst v
    have hne : ¬ E u u := fun h => ha u u h h
    simp [hne,(hp u).idem,(hp u).trace_eq_rank]
  by_cases huv : E u v
  · simp [h,huv,ha u v huv,neg_div]
  by_cases hvu : E v u
  · simp [h,huv,hvu,neg_div]
  · simp [h,huv,hvu]

end BoundaryDomains.Dedicated
