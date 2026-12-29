import Statement.Inverse.Calibration.TestRules
import Theoretical.Inverse.Calibration.PathAssign

/-! # The maps of a column depend only on its tree edges -/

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

variable {C : Layout I J S L}

theorem Tree.agree (a : Tree f) (F : I → R) (h : ∀ i ∈ a.keep, i ≠ a.base → M (a.via i)=N (a.via i))
    {i : I} (hi : i∈a.keep) : a.atAxis F M i = a.atAxis F N i := by
  induction i using WellFounded.induction (measure a.height).wf with
  | h i ih =>
    by_cases he : i = a.base
    · subst i
      rw [a.at_root,a.at_root]
    obtain ⟨hp,ht⟩ := a.prior i hi he
    have hv : a.height (a.parent i) < a.height i := by omega
    rw [a.step F M hi he,a.step F N hi he,ih _ hv hp,move,move,h i hi he]

theorem Layout.update (C : Layout I J S L) (h : C.Agreement k F M)
    (he : ∀ j, C.depth j < k → N j=M j)
    (hu : ∀ a j, C.pin a=some j → C.depth j=k → N j=(C.tree a).joinMap F M j) :
    C.Agreement (k+1) F N := by
  intro a j hj hd
  have hl i hi hn : N ((C.tree a).via i) = M ((C.tree a).via i) :=
    he _ ((C.prior a j hj i hi hn).trans_le (Nat.le_of_lt_succ hd))
  have hs := C.ends a j hj
  rw [Tree.joinMap,(C.tree a).agree F hl hs.1,(C.tree a).agree F hl hs.2]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hg|hg
  · exact (he _ hg).trans (h _ _ hj hg)
  · exact hu _ _ hj hg

end BoundaryDomains.Free
