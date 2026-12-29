import Theoretical.Inverse.Calibration.PathAssign

/-! # Reading a coordinate of a tree column -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable {f : Frame I J} {M : J → R}

theorem Tree.row (a : Tree f) (hf : Family F) (hu : f.Maps F M) {i : I}
    (hi : i∈a.keep) : F i * a.column F M = a.atAxis F M i := by
  rw [column,mul_sum,sum_eq_single_of_mem i hi]
  · exact (a.transport hf hu hi).tgt
  · exact fun j hj h => kill (sq (hf.proj _)) (a.transport hf hu hj).tgt (hf.disj _ _ h.symm)

theorem Tree.off (a : Tree f) (hf : Family F) (hu : f.Maps F M) {i : I}
    (hi : i∉a.keep) : F i * a.column F M = 0 := by
  rw [column,mul_sum]
  exact sum_eq_zero fun j hj => kill (sq (hf.proj _)) (a.transport hf hu hj).tgt
    (hf.disj _ _ (ne_of_mem_of_not_mem hj hi).symm)

theorem Tree.right (a : Tree f) (hf : Family F) (hu : f.Maps F M) :
    a.column F M * F a.base = a.column F M := by
  rw [column,sum_mul]
  exact sum_congr rfl fun i hi => (a.transport hf hu hi).src

theorem Tree.gram [Algebra ℂ R] (a : Tree f) (hf : Family F) (hu : f.Maps F M) :
    star (a.column F M) * a.column F M = (a.keep.card:ℂ) • F a.base := by
  have he (i : I) (hi : i∈a.keep) :
      star (a.atAxis F M i) * a.column F M = F a.base := by
    have ht := a.transport hf hu hi
    rw [← ht.symm.src,mul_assoc,a.row hf hu hi,ht.left]
  conv_lhs => lhs; rw [column,star_sum]
  rw [sum_mul,sum_congr rfl he,sum_const,Nat.cast_smul_eq_nsmul]

end BoundaryDomains.Free
