import Theoretical.Inverse.Calibration.ColumnPath
import Theoretical.Inverse.Calibration.LinkRank

/-! # A final edge reads an isometry between two entries of the surviving column -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Fintype I] {f : Frame I J} {M : J → R} {j : J}

omit [Fintype I] in
theorem Tree.pin (a : Tree f) (hf : Family F) (hu : f.Maps F M)
    (hs : f.src j ∈ a.keep) (ht : f.tgt j ∈ a.keep) :
    Between (F (f.src j)) (F (f.tgt j)) (a.joinMap F M j) :=
  (a.transport hf hu hs).symm.trans (a.transport hf hu ht)

omit [Fintype I] in
theorem Tree.pin_value (a : Tree f) (hf : Family F) (hu : f.Maps F M)
    (hs : f.src j ∈ a.keep) (ht : f.tgt j ∈ a.keep) :
    a.joinMap F M j * (F (f.src j) * a.column F M) = F (f.tgt j) * a.column F M := by
  rw [joinMap,a.row hf hu hs,a.row hf hu ht,mul_assoc,(a.transport hf hu hs).left,
    (a.transport hf hu ht).src]

omit [Fintype I] in
theorem Frame.separate (f : Frame I J) (hf : Family F) (j : J) : F (f.src j)*F (f.tgt j)=0 :=
  hf.disj _ _ ((f.slots j).injective.ne (by decide))

omit [Fintype I] in
theorem Tree.final_edge [Algebra ℂ R] (a : Tree f) (hf : Family F) (hu : f.Maps F M)
    (hs : f.src j ∈ a.keep) (ht : f.tgt j ∈ a.keep) :
    port (F (f.src j)) (F (f.tgt j)) (a.joinMap F M j) true * a.column F M = 0 := by
  rw [(a.pin hf hu hs ht).vanish (hf.proj _) (hf.proj _) (f.separate hf _) true]
  exact (a.pin_value hf hu hs ht).symm

theorem Tree.charge [Algebra ℂ R] (a : Tree f) (hf : Balanced D F) (hu : f.Maps F M)
    (hs : f.src j ∈ a.keep) (ht : f.tgt j ∈ a.keep) (hx : IsStarProjection X)
    (h : a.Obeys F (f.outputAt F M) X) (he : f.outputAt F M j true * X = 0) :
    D.Close (D.tr (F (f.src j)) - D.tr X) (M j) (a.joinMap F M j) := by
  have hw : F (f.tgt j)*X = M j * (F (f.src j)*X) :=
    ((hu.move j).vanish (hf.proj _) (hf.proj _) (f.separate hf.toFamily _) true X).mp he
  have hg := congrArg (fun A => A*X) (a.pin_value hf.toFamily hu hs ht)
  simp only [mul_assoc,a.recover hf hu h] at hg
  have hh : M j * (F (f.src j)*X) = a.joinMap F M j * (F (f.src j)*X) := hw.symm.trans hg.symm
  have hv := D.image_distance (hf.proj (f.src j)) (by rw [← mul_assoc,sq (hf.proj _)])
    (hu.move j).src (a.pin hf.toFamily hu hs ht).src hh
  rwa [a.full_rank hf hu h hs,D.rank_proj hx] at hv

end BoundaryDomains.Free
