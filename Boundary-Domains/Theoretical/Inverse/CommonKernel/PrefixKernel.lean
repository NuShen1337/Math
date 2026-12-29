import Theoretical.Inverse.CommonKernel.BranchKernel
import Theoretical.Inverse.CommonKernel.ColumnLength

/-! # All prefix coordinates are determined by the one root -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] (C : Columns L D d)

theorem Columns.propagate (X : Table V d) (T : Square D)
    (h : ∀ t : Step L, C.atPlace T (some t) = action X t * C.atPlace T (parent t))
    (a : Place L) : C.atPlace T a = runWord X a * C.atPlace T none := by
  let len (u : Place L) : ℕ := u.elim 0 fun t => (letters t.2.1).length+1-t.2.2.val
  have hp (t : Step L) : len (parent t) < len (some t) := by
    have hk := t.2.2.isLt
    unfold parent
    split <;> simp only [len,Option.elim_some,Option.elim_none] <;> omega
  suffices ∀ n, ∀ u : Place L, len u = n →
      C.atPlace T u = runWord X u * C.atPlace T none from this _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro (_|t) rfl
    · rw [runWord,Matrix.one_mul]
    · rw [h t,ih _ (hp t) _ rfl,run_step,Matrix.mul_assoc]

theorem Columns.prefix_read (X : Table V d) (T : Square D)
    (hi : ∀ i : Fin 3, C.axis (.inl i) * T = 0)
    (h : ∀ t : Step L, C.atPlace T (some t) = action X t * C.atPlace T (parent t)) :
    T = C.lift X * C.atPlace T none := by
  calc
    _ = (∑ i, C.axis i) * T := by rw [show ∑ i, C.axis i = 1 from C.total,Matrix.one_mul]
    _ = ∑ a : Place L, C.axis (pos a) * T := by
      rw [Matrix.sum_mul,Fintype.sum_sum_type,Finset.sum_eq_zero (fun i _ => hi i),zero_add]
      rfl
    _ = _ := by
      rw [lift,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [axis,Matrix.mul_assoc,Matrix.mul_assoc]
      exact congrArg (C.col (pos a) * ·) (C.propagate X T h a)

theorem Columns.prefix_write (X : Table V d) (K : Block ℂ d D) :
    (∀ i : Fin 3, C.axis (.inl i) * (C.lift X*K) = 0) ∧
    ∀ t : Step L, C.atPlace (C.lift X*K) (some t) =
      action X t * C.atPlace (C.lift X*K) (parent t) := by
  constructor
  · intro i
    rw [axis_zero,← Matrix.mul_assoc,idle_lift,Matrix.zero_mul]
  · intro t
    unfold atPlace
    rw [← Matrix.mul_assoc,at_lift,← Matrix.mul_assoc (C.col (pos (parent t)))ᴴ,
      at_lift,run_step,Matrix.mul_assoc]

end BoundaryDomains.Common
