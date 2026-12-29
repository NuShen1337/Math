import Theoretical.Inverse.ReaderWriter.CopyProjection
import Theoretical.Inverse.Dimension.PolarComplete

/-! # Choosing the four columns with the second prescribed by an isometry -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {F : Quad R}

theorem make_four (D : Scale R) (hf : Family F)
    (he : ∀ i, D.tr (F (false,false))=D.tr (F i))
    (hu : Between (F (false,false)) (F (true,false)) U) :
    ∃ V : Quad R, Four (F (false,false)) V ∧ (∀ i, V i * star (V i)=F i) ∧
      V (true,false)*star (V (false,false))=U := by
  choose W hw using fun i => D.transport (hf.proj (false,false)) (hf.proj i) (he i)
  let V : Quad R := fun a => if a=(false,false) then F (false,false)
    else if a=(true,false) then U else W a
  have hv (i : Answer) : Between (F (false,false)) (F i) (V i) := by
    rcases i with ⟨_|_,_|_⟩
    · exact between_self (hf.proj _)
    · exact hw _
    · exact hu
    · exact hw _
  refine ⟨V,⟨?_,fun i => (hv i).src⟩,fun i => (hv i).right,?_⟩
  · intro i j
    split
    · subst j
      exact (hv i).left
    · exact kill (hv i).symm.src (hv j).tgt (hf.disj i j (by assumption))
  · change U*star (F (false,false))=U
    rw [sa (hf.proj _),hu.src]

end BoundaryDomains.Free
