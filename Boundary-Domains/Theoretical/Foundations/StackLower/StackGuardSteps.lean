import Theoretical.Foundations.StackLower.StorageLabels

/-! # Each guard and each sequencing instruction costs one transition -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

variable {L : Layout} {s t u : Store} {i j k l : ℕ} {p q : Command}
  {b : Bool} {a : Option Bool} {w : List Command}

theorem Layout.seq_step (h : .seq p q :: w ∈ L.places) (s : Store) :
    TM2.step L.code (L.atSite (.seq p q :: w) s) = some (L.atSite (p :: q :: w) s) := by
  rw [Layout.step_at h]
  rfl

theorem Layout.branch_step (h : .branch i a p q :: w ∈ L.places)
    (hi : i ≤ L.last) (s : Store) :
    TM2.step L.code (L.atSite (.branch i a p q :: w) s) =
      some (L.atSite ((if (s i).head? = a then p else q) :: w) s) := by
  rw [Layout.step_at h,Layout.line,TM2.stepAux,TM2.stepAux,Layout.read_cell hi]
  by_cases he : (s i).head? = a
  · simp only [he,decide_true,Bool.cond_true,↓reduceIte]
    rfl
  · simp only [he,decide_false,Bool.cond_false,↓reduceIte]
    rfl

theorem Layout.done_step (h : .loop i p :: w ∈ L.places)
    (hi : i ≤ L.last) (he : s i = []) :
    TM2.step L.code (L.atSite (.loop i p :: w) s) = some (L.atSite w s) := by
  rw [Layout.step_at h,Layout.line,TM2.stepAux,TM2.stepAux,Layout.read_cell hi,he]
  rfl

theorem Layout.repeat_step (h : .loop i p :: w ∈ L.places)
    (hi : i ≤ L.last) (he : s i ≠ []) :
    TM2.step L.code (L.atSite (.loop i p :: w) s) =
      some (L.atSite (p :: .loop i p :: w) s) := by
  rw [Layout.step_at h,Layout.line,TM2.stepAux,TM2.stepAux,Layout.read_cell hi]
  cases hw : s i with
  | nil => exact (he hw).elim
  | cons => rfl

end BoundaryDomains.Bounded.Stack
