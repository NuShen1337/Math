import Theoretical.Inverse.Calibration.CrossPort
import Theoretical.Inverse.Calibration.PathSpan

/-! # Forward and reversed steps in a calibration -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Algebra ℂ R] {f : Frame I J} {M : J → R}

theorem Tree.link (a : Tree f) (hf : Family F) (hu : f.Maps F M) {i : I}
    (hi : i∈a.keep) (he : i ≠ a.base) :
    a.check F (f.outputAt F M) i * X=0 ↔ F i*X = a.move M i * (F (a.parent i)*X) := by
  simp only [check,hi,he,↓reduceIte,Frame.outputAt,move]
  have ht := hu.move (a.via i)
  rcases a.route i hi he with ⟨hl,hr⟩|⟨hl,hr⟩
  · rw [hl,hr] at ht
    simp only [hl,hr,↓reduceIte]
    exact ht.vanish (hf.proj _) (hf.proj _) (hf.disj _ _ (a.ne hi he).symm) _ _
  · rw [hl,hr] at ht
    simp only [hl,hr,a.ne hi he,↓reduceIte]
    rw [Between.swap_port]
    exact ht.symm.vanish (hf.proj _) (hf.proj _) (hf.disj _ _ (a.ne hi he).symm) _ _

theorem Tree.written (a : Tree f) (hf : Family F) (hu : f.Maps F M) :
    a.Obeys F (f.outputAt F M) (a.column F M) := by
  intro i
  by_cases hi : i∈a.keep
  · by_cases he : i=a.base
    · simp [check,he,a.mem]
    · rw [a.link hf hu hi he,a.row hf hu hi,a.row hf hu (a.prior i hi he).1,a.step F M hi he]
  · simpa only [check,hi,↓reduceIte] using a.off hf hu hi

theorem Tree.follow (a : Tree f) (hf : Family F) (hu : f.Maps F M)
    (h : a.Obeys F (f.outputAt F M) X) {i : I} (hi : i∈a.keep) :
    F i * X = a.atAxis F M i * X := by
  induction i using WellFounded.induction (measure a.height).wf with
  | h i ih =>
    by_cases he : i=a.base
    · subst i
      rw [a.at_root]
    obtain ⟨hp,ht⟩ := a.prior i hi he
    have hv : a.height (a.parent i) < a.height i := by omega
    rw [(a.link hf hu hi he).mp (h i),ih _ hv hp,a.step F M hi he,mul_assoc]

end BoundaryDomains.Free
