import Statement.Inverse.SharedReader.PanelData
import Theoretical.Inverse.Dimension.OrthogonalSum

/-! # Orthogonal pairs of events and their common mass -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {F : Quad R}

theorem Family.mul (h : Family F) (i j : Answer) :
    F i * F j = if i=j then F i else 0 := by
  split
  · subst j
    exact sq (h.proj _)
  · exact h.disj _ _ (by assumption)

omit [StarRing R] in
theorem pick_sum (F : Quad R) (c : Cell) :
    pick F c false + pick F c true = mass F := by
  cases c <;> simp [pick,mass,position,Fintype.sum_prod_type] <;> abel

theorem Family.event (h : Family F) (c : Cell) (s : Bool) : IsStarProjection (pick F c s) :=
  (h.proj _).add (h.proj _) (h.disj _ _ (by cases c <;> cases s <;> decide))

theorem Family.mass_proj (h : Family F) : IsStarProjection (mass F) :=
  h.total _

theorem Family.inside (h : Family F) (c : Cell) (s : Bool) : mass F * pick F c s = pick F c s := by
  rw [pick,mul_add]
  exact congrArg₂ (·+·) (h.select _ (mem_univ _)) (h.select _ (mem_univ _))

theorem Family.joint (h : Family F) (s t : Bool) :
    pick F .fst s * pick F .snd t = F (s,t) := by
  cases s <;> cases t <;> simp [pick,position,add_mul,mul_add,h.mul]

theorem Family.joint_rev (h : Family F) (s t : Bool) :
    pick F .snd t * pick F .fst s = F (s,t) := by
  simpa only [star_mul,sa (h.event _ _),sa (h.proj _)] using congrArg star (h.joint s t)

end BoundaryDomains.Free
