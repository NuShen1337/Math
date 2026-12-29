import Theoretical.Bounds.Binary.ParentWeights
import Theoretical.Bounds.Binary.PastOrder
import Statement.Bounds.Binary.RevealData

/-! # The increment of total row energy -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
variable {r : A → Fin m} {c : A → ℝ} {f g : Word A → ℝ}

theorem running_step (r : A → Fin m) (c : A → ℝ) (w : Weight A)
    (a : A) (x : Word A) (i : Fin m) :
    running r c w (insert a (past a)) x i =
      (if r a = i then c a else 0)*signal w a x + running r c w (past a) x i := by
  unfold running
  rw [sum_insert (show a ∉ past a from fun h => lt_irrefl _ (mem_past.mp h))]

theorem row_increment (r : A → Fin m) (c : A → ℝ) (w : Weight A)
    (a : A) (x : Word A) :
    (∑ i, (running r c w (insert a (past a)) x i)^2) -
      (∑ i, (running r c w (past a) x i)^2) =
      (c a)^2 - (c a)^2*(bias w a x)^2 + slope r c w a x*signal w a x := by
  rw [← Finset.sum_sub_distrib,sum_eq_single (r a)]
  · rw [running_step,ite_eq_left rfl]
    unfold slope prior
    have hi := congrArg (fun t => (c a)^2*t) (signal_identity w a x)
    linarith only [hi]
  · intro i _ h
    rw [running_step,ite_eq_right (Ne.symm h),zero_mul,zero_add,sub_self]
  · simp

end BoundaryDomains.Bounds.Local
