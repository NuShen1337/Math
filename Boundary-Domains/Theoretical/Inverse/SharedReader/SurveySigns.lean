import Theoretical.Inverse.SharedReader.EventRules
import Statement.Inverse.SharedReader.OutputData

/-! # Sign rules on the occupied subspace of a question -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {F : Quad R}

theorem Family.mark_sa (h : Family F) (c : Cell) : star (mark F c) = mark F c := by
  rw [mark,star_sub,sa (h.event _ _),sa (h.event _ _)]

theorem Family.mark_inside (h : Family F) (c : Cell) : mass F * mark F c = mark F c := by
  rw [mark,mul_sub,h.inside,h.inside]

theorem Family.square (h : Family F) (c : Cell) : mark F c * mark F c = mass F := by
  rw [← pick_sum F c]
  cases c <;> simp [mark,pick,position,sub_mul,mul_sub,add_mul,mul_add,h.mul] <;> abel

theorem Family.pair (h : Family F) : mark F .fst * mark F .snd = mark F .pair := by
  rw [mark,mark,sub_mul,mul_sub,mul_sub,h.joint,h.joint,h.joint,h.joint]
  simp [mark,pick,position]
  abel

theorem Family.exchange (h : Family F) : mark F .snd * mark F .fst = mark F .fst * mark F .snd := by
  rw [h.pair]
  simpa only [star_mul,h.mark_sa] using congrArg star h.pair

theorem Family.cancel_first (h : Family F) :
    mark F .fst * mark F .pair = mark F .snd := by
  rw [← h.pair,← mul_assoc,h.square,h.mark_inside]

theorem Family.cancel_second (h : Family F) :
    mark F .snd * mark F .pair = mark F .fst := by
  rw [← h.pair,← h.exchange,← mul_assoc,h.square,h.mark_inside]

omit [StarRing R] in
theorem odd_mark (F : Quad R) : mark F .odd = -mark F .pair := by
  simp [mark,pick,position]

omit [StarRing R] in
theorem twice_pick (F : Quad R) (c : Cell) (s : Bool) :
    (2:ℕ) • pick F c s = mass F + signed s (mark F c) := by
  rw [← pick_sum F c]
  cases s <;> simp [mark,signed,two_smul]
  abel

end BoundaryDomains.Free
