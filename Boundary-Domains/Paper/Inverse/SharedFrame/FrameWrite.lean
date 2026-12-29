import Theoretical.Inverse.SharedFrame.FrameExtend
import Paper.Inverse.ReaderWriter.RebuildPanel

/-! # Installing all full readers on a prescribed partition -/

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

theorem Frame.write (f : Frame I J) (h : Balanced D F) {M : J → R} (hm : f.Maps F M) :
    ∃ X, f.Ideal D X M ∧ axis X = F := by
  choose g hg hf ht hc ho using fun j => build_panel D (f.selected h.toFamily j)
    (fun _ => h.equal _ _) (hm.move j)
  let X : Label I J → R := Sum.elim F (fun ⟨j,p,a⟩ => g j p.val a)
  have hv (j : J) (p : Prompt) : f.view X j p = g j p := by
    cases p
    · exact (hg j).symm
    all_goals rfl
  have hx : Balanced D (axis X) := h
  have hy : f.Valid X := by
    refine ⟨h.toFamily,?_,?_,?_⟩
    · intro j p
      rw [hv]
      exact hf j p
    · intro j p a i hi
      rw [hv]
      exact f.repeated h.toFamily j (hf _ _) (ht _ _) _ _ hi
    · intro j
      rw [show f.view X j=g j from funext (hv j)]
      exact hc j
  refine ⟨X,⟨hy,hx,hm,?_,f.loss_zero hx ?_⟩,rfl⟩
  · intro j s
    exact ho j s
  · intro j p
    rw [hv,hv,hg]
    exact ht j p

end BoundaryDomains.Free
