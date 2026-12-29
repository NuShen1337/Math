import Theoretical.Inverse.Payment.QuestionLoss

/-! # An erasure bound for all the forbidden products at once -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem closed_all (D : Scale R) : Closed D (⊤ : Subring R) :=
  ⟨fun _ _ => Subring.mem_top _⟩

theorem Game.rejected {G : Game n q} (hs : G.sound D) (hp : IsStarProjection P)
    {f : Fin n → R} (h : Cells P f) :
    D.tr P/2 ≤ G.localCost D P f + clashes D f G.cross := by
  obtain ⟨g,_,hg,he,_,_,ha,hw⟩ := (closed_all D).trim h (fun _ => Subring.mem_top _)
    (G.inner ∪ G.cross)
  have hv := hs P g hp ⟨hg,he,fun a hi => ha a (mem_union_left _ hi)⟩
  rw [Game.loss,sum_eq_zero (fun a hi => by rw [ha a (mem_union_right _ hi),map_zero]),
    add_zero] at hv
  rw [G.clash_sum,add_assoc] at hw
  have hy := G.hole_charge D hp f g _ hw
  unfold Game.localCost
  linarith

end BoundaryDomains.Payment
