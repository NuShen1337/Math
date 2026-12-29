import Theoretical.Inverse.SharedFrame.FrameRead

/-! # All five fresh questions can reuse exactly the same unused axes -/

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

omit [Fintype I] in
theorem Frame.selected (f : Frame I J) (h : Family F) (j : J) :
    Family (fun a => F (f.slots j a)) :=
  ⟨fun _ => h.proj _,fun _ _ he => h.disj _ _ ((f.slots j).injective.ne he)⟩

theorem Frame.repeated (f : Frame I J) (h : Family F) (j : J)
    {A : Quad R} (ha : Family A) (hm : mass A = mass (fun a => F (f.slots j a)))
    (a : Answer) (i : I) (hi : i ∈ f.rest j) : A a * F i = 0 := by
  have ht : mass A * F i = 0 := by
    rw [hm,mass,sum_mul]
    refine sum_eq_zero fun b _ => h.disj _ _ ?_
    exact fun e => (mem_sdiff.mp hi).2 (mem_map.mpr ⟨b,mem_univ _,e⟩)
  exact kill (flip ha.mass_proj (ha.proj _) (ha.select _ (mem_univ _))) (sq (h.proj _)) ht

theorem Frame.complete (f : Frame I J) (h : Balanced D (axis X)) (j : J) (p : Prompt)
    (hm : mass (f.view X j p) = mass (f.view X j .r₁)) :
    f.points (fun u => D.tr (X u)) j p = 1 := by
  have he := f.tr_points D X j p
  rw [hm,← f.tr_points D X,f.first_cost,← map_sum,h.full,D.unit,sub_self] at he
  exact (sub_eq_zero.mp he).symm

theorem Frame.loss_zero [Fintype J] (f : Frame I J) (h : Balanced D (axis X))
    (hm : ∀ j p, mass (f.view X j p)=mass (f.view X j .r₁)) : f.loss D X = 0 := by
  rw [f.loss_sum,← map_sum,h.full,D.unit,sub_self,zero_add]
  exact sum_eq_zero fun j _ => sum_eq_zero fun p _ =>
    sub_eq_zero.mpr (f.complete h j p.val (hm _ _)).symm

end BoundaryDomains.Free
