import Theoretical.Foundations.StackLower.StorageUpdates

/-! # Data instructions leave the internal state empty -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

variable {L : Layout} {s t u : Store} {i j k l : ℕ} {p q : Command}
  {b : Bool} {a : Option Bool} {w : List Command}

theorem Layout.pass_step (h : .pass :: w ∈ L.places) (s : Store) :
    TM2.step L.code (L.atSite (.pass :: w) s) = some (L.atSite w s) := by
  rw [Layout.step_at h]
  rfl

theorem Layout.push_step (h : .push i b :: w ∈ L.places) (hi : i ≤ L.last) (s : Store) :
    TM2.step L.code (L.atSite (.push i b :: w) s) =
      some (L.atSite w (put s i (b :: s i))) := by
  rw [Layout.step_at h,Layout.line,TM2.stepAux,Layout.read_cell hi,
    ← Layout.cells_put (by omega : i < L.last+2)]
  rfl

theorem Layout.pop_step (h : .pop i :: w ∈ L.places) (hi : i ≤ L.last) (s : Store) :
    TM2.step L.code (L.atSite (.pop i :: w) s) =
      some (L.atSite w (put s i (s i).tail)) := by
  rw [Layout.step_at h,Layout.line,TM2.stepAux,Layout.read_cell hi,
    ← Layout.cells_put (by omega : i < L.last+2)]
  rfl

theorem Layout.copy_step (h : .read i j :: w ∈ L.places)
    (hi : i ≤ L.last) (hj : j ≤ L.last) (s : Store) :
    TM2.step L.code (L.atSite (.read i j :: w) s) =
      some (L.atSite w (put s j ((s i).head?.getD false :: s j))) := by
  rw [Layout.step_at h,Layout.line,TM2.stepAux,TM2.stepAux,
    Layout.read_cell hi,Layout.read_cell hj,← Layout.cells_put (by omega : j < L.last+2)]
  rfl

end BoundaryDomains.Bounded.Stack
