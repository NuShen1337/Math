import Statement.Inverse.Calibration.TreeLink
import Theoretical.Inverse.Dimension.EqualizeMap

/-! # Transport along a path that may traverse a reader backwards -/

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

theorem Between.signed (h : Between P Q U) (s : Bool) : Between P Q (Free.signed s U) := by
  cases s
  · exact h
  · change Between P Q (-U)
    exact ⟨by rw [star_neg,neg_mul_neg,h.left],by rw [star_neg,neg_mul_neg,h.right],
      by rw [neg_mul,h.src],by rw [mul_neg,h.tgt]⟩

omit [Ring R] [StarRing R] in
theorem Tree.ne (a : Tree f) {i : I} (hi : i∈a.keep) (he : i ≠ a.base) : i ≠ a.parent i := by
  intro h
  have ht := congrArg a.height h
  have hd := (a.prior i hi he).2
  omega

theorem Tree.mapping (a : Tree f) (hu : f.Maps F M) {i : I}
    (hi : i∈a.keep) (he : i ≠ a.base) :
    Between (F (a.parent i)) (F i) (a.move M i) := by
  unfold move
  apply Between.signed
  have ht := hu.move (a.via i)
  rcases a.route i hi he with ⟨hl,hr⟩|⟨hl,hr⟩
  · rw [hl,hr] at ht
    simpa only [hl,↓reduceIte] using ht
  · rw [hl,hr] at ht
    simpa only [hr,a.ne hi he,↓reduceIte] using ht.symm

theorem Tree.at_root (a : Tree f) (F : I → R) (M : J → R) :
    a.atAxis F M a.base = F a.base := by
  unfold atAxis
  cases a.height a.base <;> simp [walk]

theorem Tree.step (a : Tree f) (F : I → R) (M : J → R) {i : I}
    (hi : i∈a.keep) (he : i ≠ a.base) :
    a.atAxis F M i = a.move M i * a.atAxis F M (a.parent i) := by
  unfold atAxis
  rw [(a.prior i hi he).2,walk]
  simp only [he,↓reduceIte]

theorem Tree.transport (a : Tree f) (hf : Family F) (hu : f.Maps F M) {i : I}
    (hi : i∈a.keep) : Between (F a.base) (F i) (a.atAxis F M i) := by
  induction i using WellFounded.induction (measure a.height).wf with
  | h i ih =>
    by_cases he : i=a.base
    · subst i
      rw [a.at_root]
      exact between_self (hf.proj _)
    obtain ⟨hp,ht⟩ := a.prior i hi he
    have hv : a.height (a.parent i) < a.height i := by omega
    rw [a.step F M hi he]
    exact (ih _ hv hp).trans (a.mapping hu hi he)

end BoundaryDomains.Free
