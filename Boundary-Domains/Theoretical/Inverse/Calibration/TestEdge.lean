import Statement.Inverse.Calibration.TestRules
import Theoretical.Inverse.Calibration.FinalResidual

/-! # Retaining a calibration test on the common kernel of all new constraints -/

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

theorem Layout.Valid.test_proj (h : C.Valid X) (a : S) : IsStarProjection (C.test X a) :=
  (h.extra a).family.proj _

omit [Fintype I] in
theorem Scale.Close.cross (h : D.Close x A B) (he : A*Z=0) : D.rk (B*Z) ≤ x := by
  have ht := h.symm.right Z
  rw [he] at ht
  exact ht.zero

theorem Layout.Near.hold [Algebra ℂ R] (h : C.Near D δ b X F M) (hv : C.Valid X)
    (hb : 0 ≤ b) (a : S) :
    ∃ E, IsStarProjection E ∧ C.test X a * E=E ∧
      (C.tree a).Obeys F (C.frame.outputAt F M) E ∧
      D.tr (C.test X a) ≤ D.tr E + Fintype.card I * b := by
  refine D.constrain_all (hv.test_proj a) univ ((C.tree a).check F (C.frame.outputAt F M)) ?_ |>.imp
    (fun E he => ⟨he.1,he.2.1,fun i => he.2.2.1 i (mem_univ _),by simpa only [card_univ] using he.2.2.2⟩)
  intro i _
  apply Scale.Close.cross _ (hv.checks a i)
  unfold Tree.check
  split
  · split
    · exact D.near 0 hb
    · exact h.graphs _ _
  · exact h.axes _

end BoundaryDomains.Free
