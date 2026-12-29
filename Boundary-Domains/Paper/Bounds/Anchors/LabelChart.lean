import Statement.Bounds.Anchors.AspectData
import Paper.Bounds.Anchors.ReadPoints

/-! # Recovering the prescribed distances after changing the base anchor -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {A : Chart V B} {Y : Points V B m}
    {a : Fin (B+1) → Space B} {t : V → Bool → Space B}

theorem anchor_pair (hy : Anchored A b Y)
    (ha : ∀ i, A.axis i = α • a i.succ - α • a 0) (j k : Fin (B+1)) :
    ‖anchor Y j-anchor Y k‖^2 = ‖α • a j - α • a k‖^2 := by
  cases j using Fin.cases <;> cases k using Fin.cases
  · simp
  · rename_i k
    simp only [anchor,Fin.cases_zero,Fin.cases_succ]
    rw [norm_sub_rev,hy.radius,ha,norm_sub_rev]
  · simp only [anchor,Fin.cases_zero,Fin.cases_succ,hy.radius,ha]
  · simp only [anchor,Fin.cases_succ,hy.pairs,ha,based_difference]

theorem anchor_data (hy : Anchored A b Y)
    (ha : ∀ i, A.axis i = α • a i.succ - α • a 0)
    (ht : ∀ v i, A.label v i = α • t v i - α • a 0)
    (j : Fin (B+1)) (v : V) (i : Bool) :
    ‖anchor Y j-Y.data v i‖^2 = ‖α • a j - α • t v i‖^2 + b^2 := by
  cases j using Fin.cases
  · simp only [anchor,Fin.cases_zero]
    rw [norm_sub_rev,hy.first,ht,norm_sub_rev]
  · simp only [anchor,Fin.cases_succ]
    rw [norm_sub_rev,hy.others,ht,ha,based_difference,norm_sub_rev]

end BoundaryDomains.Bounds.Anchor
