import Statement.Inverse.SharedFrame.FrameCost
import Theoretical.Inverse.Dimension.OrthogonalSum

/-! # All questions lie in the same four-coordinate corner -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Fintype I] {f : Frame I J} {X : Label I J → R}

omit [Ring R] [StarRing R] [Fintype I] in
theorem Frame.base (f : Frame I J) (X : Label I J → R) (j : J) :
    f.view X j .r₁ = fun a => axis X (f.slots j a) :=
  rfl

omit [Ring R] [StarRing R] [Fintype I] in
theorem Frame.output (f : Frame I J) (X : Label I J → R) (j : J) (s : Bool) :
    f.view X j .c₂ (false,s) = socket X j s :=
  rfl

theorem Frame.Valid.corner (h : f.Valid X) (j : J) :
    IsStarProjection (f.space X j) :=
  (h.family.total _).one_sub

theorem Frame.Valid.inside (h : f.Valid X) (j : J) (p : Prompt) :
    f.space X j * mass (f.view X j p) = mass (f.view X j p) := by
  unfold space mass
  rw [sub_mul,one_mul,sub_eq_self,sum_mul]
  apply sum_eq_zero
  intro i hi
  rw [mul_sum]
  exact sum_eq_zero fun a _ => rev ((h.groups j p).proj _) (h.family.proj _) (h.absent j p a i hi)

omit [StarRing R] in
theorem Frame.parts (f : Frame I J) (v : I → R) (j : J) :
    (∑ a, v (f.slots j a)) + (∑ i ∈ f.rest j, v i) = ∑ i, v i := by
  let s := univ.map (f.slots j)
  have h := sum_add_sum_compl s v
  rw [show s = univ.map (f.slots j) from rfl,sum_map] at h
  exact h

theorem Frame.tr_points (f : Frame I J) (D : Scale R) (X : Label I J → R) (j : J) (p : Prompt) :
    1 - f.points (fun u => D.tr (X u)) j p =
      D.tr (f.space X j) - D.tr (mass (f.view X j p)) := by
  simp only [points,space,mass,map_sub,map_sum,D.unit,axis,view]
  abel

end BoundaryDomains.Free
