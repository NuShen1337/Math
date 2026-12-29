import Theoretical.Bounds.Binary.Conditional

/-! # Successive conditional biases and innovations -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

theorem share_lt_one (hw : ∀ z, 0 < w z) (a : A) (x : Word A) :
    share w a x true < 1 := by
  linarith [share_sum hw a x,positive_share hw a x false]

theorem bias_bound (hw : ∀ z, 0 < w z) (a : A) (x : Word A) :
    |bias w a x| ≤ 1 := by
  unfold bias
  rw [abs_le]
  constructor <;> linarith [share_lt_one hw a x,positive_share hw a x true]

theorem bias_square (hw : ∀ z, 0 < w z) (a : A) (x : Word A) :
    (bias w a x)^2 ≤ 1 := by
  simpa using sq_le_sq.mpr (show |bias w a x| ≤ |(1 : ℝ)| by simpa using bias_bound hw a x)

theorem signal_square (hw : ∀ z, 0 < w z) (a : A) (x : Word A) :
    (signal w a x)^2 ≤ 4 := by
  unfold signal
  split <;> nlinarith [bias_square hw a x,sq_nonneg (1+bias w a x),sq_nonneg (1-bias w a x)]

theorem signal_identity (w : Weight A) (a : A) (x : Word A) :
    (signal w a x)^2 = 1 - (bias w a x)^2 - 2*bias w a x*signal w a x := by
  unfold signal
  split <;> ring

theorem predictable_bias (w : Weight A) (a : A) : known (past a) (bias w a) := by
  intro x y h
  unfold bias share size side
  rw [cell_eq h]

theorem earlier_signal (w : Weight A) (h : idx a < idx b) : known (past b) (signal w a) := by
  intro x y hxy
  have hp : agree (past a) x y :=
    fun i hi => hxy i (mem_past.mpr ((mem_past.mp hi).trans h))
  unfold signal
  rw [hxy a (mem_past.mpr h),predictable_bias w a x y hp]

theorem centered (hw : ∀ z, 0 < w z) (a : A) {f : Word A → ℝ} (h : known (past a) f) :
    moment w (fun x => f x * signal w a x) = 0 := by
  rw [← tower hw (past a)]
  unfold moment
  apply Finset.sum_eq_zero
  intro x _
  let c := fun i : Bool => f x * ((if i then 1 else -1)-bias w a x)
  rw [average_side a x c (by
    intro y hy
    unfold c signal
    rw [← h x y (mem_cell.mp hy),← predictable_bias w a x y (mem_cell.mp hy)])]
  unfold c bias
  simp only [ite_true,Bool.false_eq_true,ite_false]
  rw [show share w a x false = 1-share w a x true by linarith [share_sum hw a x]]
  ring

theorem next_cell (h : y ∈ cell (past a) x) :
    cell (insert a (past a)) y = side a x (y a) := by
  unfold side
  rw [cell_eq (mem_cell.mp h)]
  ext z
  simp only [mem_filter,mem_cell,agree,forall_mem_insert]
  exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩

end BoundaryDomains.Bounds.Local
