import Paper.Inverse.SharedFrame.FrameWrite

/-! # A private frame with an arbitrary prescribed root projection -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Fintype I] [Fintype J] [Algebra ℂ R] [StarModule ℂ R]

theorem Frame.private_at (f : Frame I J) (hp : IsStarProjection P)
    (hu : Fintype.card I * D.tr P = 1) :
    ∃ (X : Label I J → R) (M : J → R), f.Ideal D X M ∧ axis X f.root=P := by
  obtain ⟨F,hf,hs,he,ht⟩ := D.private_frame f.root hp hu
  have hb : Balanced D F := ⟨hf,hs,fun i => by rw [he,hu]⟩
  choose M hm using fun j => D.transport (hf.proj (f.src j)) (hf.proj (f.tgt j)) (hb.equal _ _)
  obtain ⟨X,hx,hg⟩ := f.write hb (M:=M) ⟨hm⟩
  exact ⟨X,M,hx,by rw [hg,ht]⟩

end BoundaryDomains.Free
