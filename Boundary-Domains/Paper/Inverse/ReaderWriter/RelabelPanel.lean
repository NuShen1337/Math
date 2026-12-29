import Theoretical.Inverse.ReaderWriter.TransferPanel
import Paper.Foundations.Reader.SharedCorner

/-! # Transport of every answer and every disagreement edge -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable [Algebra ℂ R] [StarModule ℂ R] {V : Quad R}

theorem transport_grid (h : Four P V) {K : Square 4} {g : Grid 4} (hg : Complete K g) :
    let L : Board R := fun p a => liftBlock V (g.answers p a)
    (∀ p, Family (L p)) ∧ (∀ p, mass (L p) = liftBlock V K) ∧ conflict L := by
  intro L
  refine ⟨fun p => h.preserve (hg.at_prompt p),?_,?_⟩
  · intro p
    unfold L mass
    rw [← lift_sum,sum_answers,(hg.at_prompt p).full]
  · intro k hk s t u
    unfold L
    rw [← h.product,hg.contact k hk s t u,lift_zero]

end BoundaryDomains.Free
