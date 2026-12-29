import Theoretical.Inverse.SharedFrame.FillerMass
import Theoretical.Inverse.SharedReader.EventRules

/-! # The local mass lost by each question is paid only once -/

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

theorem Frame.Valid.point_le (h : f.Valid X) (D : Scale R) (j : J) (p : Prompt) :
    0 ≤ 1 - f.points (fun u => D.tr (X u)) j p := by
  rw [f.tr_points D X,sub_nonneg]
  exact D.le (h.corner _) (h.groups j p).mass_proj (h.inside j p)

theorem Frame.first_cost (f : Frame I J) (D : Scale R) (X : Label I J → R) (j : J) :
    f.points (fun u => D.tr (X u)) j .r₁ = ∑ i, D.tr (axis X i) := by
  have he := congrArg D.tr (f.parts (axis X) j)
  rw [map_add,map_sum,map_sum,map_sum] at he
  exact he

theorem Frame.loss_sum [Fintype J] (f : Frame I J) (D : Scale R) (X : Label I J → R) :
    f.loss D X = (1 - ∑ i, D.tr (axis X i)) +
      ∑ j, ∑ p : Extra, (1 - f.points (fun u => D.tr (X u)) j p.val) := by
  simp only [loss,frameSize,score,Nat.cast_add,Nat.cast_one,Nat.cast_mul,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,mul_one,axis]
  ring

end BoundaryDomains.Free
