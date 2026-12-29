import Theoretical.Inverse.Calibration.SignedWire
import Theoretical.Inverse.Calibration.ColumnRank

/-! # The root determines the entire surviving column -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Fintype I] [Algebra ℂ R] {f : Frame I J} {M : J → R}

theorem Tree.recover (a : Tree f) (hf : Balanced D F) (hu : f.Maps F M)
    (h : a.Obeys F (f.outputAt F M) X) : a.column F M * X = X := by
  have ht : (∑ i, F i * X) = X := by rw [← sum_mul,hf.full,one_mul]
  rw [column,sum_mul]
  refine Eq.trans ?_ ht
  rw [← sum_subset (subset_univ a.keep) (f:=fun i => F i * X) (by
    intro i _ hi
    simpa only [check,hi,↓reduceIte] using h i)]
  exact sum_congr rfl fun i hi => (a.follow hf.toFamily hu h hi).symm

theorem Tree.contains (a : Tree f) (hf : Balanced D F) (hu : f.Maps F M)
    (h : a.Obeys F (f.outputAt F M) X) : a.projection F M * X = X := by
  rw [← a.recover hf hu h,← mul_assoc,a.fixes hf.toFamily hu]

theorem Tree.full_rank (a : Tree f) (hf : Balanced D F) (hu : f.Maps F M)
    (h : a.Obeys F (f.outputAt F M) X) {i : I} (hi : i∈a.keep) :
    D.rk (F i * X) = D.rk X := by
  refine (D.rank_mul _ _).antisymm ?_
  have ht := a.transport hf.toFamily hu hi
  have he : a.column F M * (star (a.atAxis F M i) * (F i * X)) = X := by
    rw [a.follow hf.toFamily hu h hi,← mul_assoc (star _),ht.left,
      ← mul_assoc,a.right hf.toFamily hu,a.recover hf hu h]
  exact (congrArg D.rk he.symm).le.trans ((D.rank_mul _ _).trans (D.rank_mul _ _))

end BoundaryDomains.Free
