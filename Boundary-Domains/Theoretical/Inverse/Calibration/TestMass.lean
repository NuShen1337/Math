import Statement.Inverse.Calibration.ControlIdeal
import Theoretical.Inverse.SharedFrame.FrameRead

/-! # The old test vertex has almost exactly one axis of trace -/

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

variable [Fintype I] [Fintype J] [Fintype S] [Fintype L]
variable {C : Layout I J S L} {X : Control I J S L → R}

theorem Layout.loss_sum (C : Layout I J S L) (D : Scale R) (X : Control I J S L → R) :
    C.deficit D X = C.frame.loss D (main X) + ∑ a, (C.aux a).loss D (side X a) := by
  simp only [deficit,controlSize,fee,Frame.loss,Nat.cast_add,Nat.cast_mul,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul]
  unfold main side
  ring

theorem Layout.Valid.charge (h : C.Valid X) (D : Scale R) :
    0 ≤ C.deficit D X ∧ C.frame.loss D (main X) ≤ C.deficit D X ∧
      ∀ a, (C.aux a).loss D (side X a) ≤ C.deficit D X := by
  have hf := (h.base.costs D).1
  have ht a := ((h.extra a).costs D).1
  have hl : 0 ≤ ∑ a, (C.aux a).loss D (side X a) := sum_nonneg fun i _ => ht i
  rw [C.loss_sum]
  exact ⟨add_nonneg hf hl,le_add_of_nonneg_right hl,fun a =>
    (single_le_sum (fun i _ => ht i) (mem_univ a)).trans (le_add_of_nonneg_left hf)⟩

theorem Layout.Valid.start [Algebra ℂ R] (h : C.Valid X) (he : C.deficit D X ≤ δ)
    (hp : IsStarProjection P) (hu : Fintype.card I * D.tr P=1) :
    ∃ F M, C.Near D δ (42120*δ) X F M := by
  obtain ⟨hd,hf,hg⟩ := h.charge D
  have hh := hd.trans he
  obtain ⟨F,M,ha,hb,hc,hm⟩ := h.base.read (hf.trans he) hp hu
  refine ⟨F,M,ha,hb,fun i => (hc i).weak (by linarith),hm,?_⟩
  intro a i
  have ht := (h.extra a).average ((hg a).trans he) (ha.amount i) (C.aux a).root
  unfold test
  exact ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩

end BoundaryDomains.Free
