import Theoretical.Inverse.ReaderWriter.CopyAdjoint
import Theoretical.Inverse.ReaderWriter.CopyProduct
import Theoretical.Inverse.ReaderWriter.StandardUnits
import Theoretical.Inverse.SharedReader.EventRules

/-! # A four-axis representation preserves orthogonal families -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable [Algebra ℂ R] [StarModule ℂ R] {V : Quad R}

theorem Four.project (h : Four P V) {A : Square 4} (ha : IsProjection A) :
    IsStarProjection (liftBlock V A) :=
  ⟨show liftBlock V A * liftBlock V A = _ by rw [← h.product,ha.idem],
    show star (liftBlock V A) = _ by rw [← lift_star,ha.hermitian]⟩

theorem Four.preserve (h : Four P V) {M : Question 4} {K : Square 4}
    (hm : Resolution K M) : Family (fun i => liftBlock V (M i)) := by
  refine ⟨fun i => h.project (hm.proj i),fun i j hij => ?_⟩
  rw [← h.product,hm.orth i j hij,lift_zero]

end BoundaryDomains.Free
