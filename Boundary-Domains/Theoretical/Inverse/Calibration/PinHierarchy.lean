import Theoretical.Inverse.Calibration.ChangeMap
import Theoretical.Inverse.Calibration.TestMass

/-! # The repair bound is computed from axis count and dependency depth -/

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

variable [Fintype I] [Fintype J] [Fintype S] [Fintype L] [Algebra ℂ R]
variable {C : Layout I J S L} {X : Control I J S L → R}

theorem Layout.Valid.iterate (h : C.Valid X) (he : C.deficit D X ≤ δ)
    (hp : IsStarProjection P) (hu : Fintype.card I * D.tr P=1) (k : ℕ) :
    ∃ F M, C.Near D δ ((fixCost (Fintype.card I) k:ℝ)*δ) X F M ∧ C.Agreement k F M := by
  have hd := (h.charge D).1.trans he
  induction k with
  | zero =>
    obtain ⟨F,M,hf⟩ := h.start he hp hu
    refine ⟨F,M,?_,fun _ _ _ hl => (Nat.not_lt_zero _ hl).elim⟩
    simpa only [fixCost,Nat.cast_ofNat] using hf
  | succ k ih =>
    obtain ⟨F,M,hf,hm⟩ := ih
    obtain ⟨N,hn,ht⟩ := hf.next h hd (by positivity) hm
    refine ⟨F,N,?_,ht⟩
    rw [show (fixCost (Fintype.card I) (k+1):ℝ)*δ =
      (fixCost (Fintype.card I) k:ℝ)*δ + 2*(107*δ+(Fintype.card I+1:ℝ)*
        ((fixCost (Fintype.card I) k:ℝ)*δ)) by
      rw [fixCost]
      push_cast
      ring]
    exact hn

end BoundaryDomains.Free
