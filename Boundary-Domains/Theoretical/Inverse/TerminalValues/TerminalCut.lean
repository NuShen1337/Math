import Statement.Inverse.TerminalValues.IdealBonus
import Theoretical.Inverse.Dimension.CutFamily
import Theoretical.Inverse.Calibration.TestEdge

/-! # Terminals only shrink, so edges between them survive the repair -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L H : Type} {F G : I → R} {b : ℝ}
variable {f : Frame I J} {M N : J → R} {Y : J → Bool → R} {v : I → R}
variable [Fintype I] {C : Layout I J S L} {X : Control I J S L → R}

variable {A : Terminals I J S V} {Z : V → R} {X' : Control I J S L → R} {D : Scale R}

omit [Fintype I] in
theorem Terminals.trim (hp : Packed A.graph.Adj Z) (h : A.contactsOK C X Z)
    (he : ∀ u, D.Close b (X (C.exposed u)) (X' (C.exposed u))) :
    ∃ W : V → R, Packed A.graph.Adj W ∧ A.contactsOK C X' W ∧ ∀ i,
      D.tr (Z i) ≤ D.tr (W i) + (A.neighbors i).card * b := by
  choose W hw hs hc ht using fun i => D.constrain_all (hp.proj i) (A.neighbors i)
    (fun u => X' (C.exposed u)) (fun u hu => (he u).cross (h i u hu))
  refine ⟨W,⟨hw,?_⟩,hc,ht⟩
  intro i j e
  exact kill (flip (hp.proj _) (hw i) (hs i)) (hs j) (hp.edge _ _ e)

omit [Fintype I] in
theorem Terminals.price [Fintype V] (A : Terminals I J S V) (D : Scale R)
    {Z W : V → R} (h : ∀ i, D.tr (Z i) ≤ D.tr (W i) + (A.neighbors i).card * b) :
    A.fee (fun i => D.tr (Z i)) ≤ A.fee (fun i => D.tr (W i)) + A.bill * b := by
  unfold fee bill
  rw [Nat.cast_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.cast_mul,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

end BoundaryDomains.Free
