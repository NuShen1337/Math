import Theoretical.Inverse.Calibration.WriteTests
import Paper.Inverse.SharedFrame.FreshFrame

/-! # Private readers are rebuilt independently with the prescribed test as root -/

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

variable [Fintype I] [Fintype J] [Fintype S] [Fintype L] [Algebra ℂ R] [StarModule ℂ R]
variable {C : Layout I J S L}

theorem Layout.materialize (hf : Balanced D F) (hm : C.frame.Maps F M)
    (ha : C.Agreement C.levels F M) :
    ∃ X, C.Ideal D X ∧ axis (main X) = F ∧
      socket (main X) = C.frame.outputAt F M ∧
      ∀ a, C.test X a = (C.tree a).projection F M := by
  obtain ⟨Y,hy,he⟩ := C.frame.write hf hm
  have hg : socket Y = C.frame.outputAt F M := by
    funext j s
    rw [hy.graphs,he,Frame.outputAt]
  have hu a : Fintype.card I * D.tr ((C.tree a).projection F M)=1 := by
    rw [(C.tree a).amount D hf.toFamily hm,hf.amount]
  choose Z N hz ht using fun a => (C.aux a).private_at ((C.tree a).proj hf.toFamily hm) (hu a)
  let X : Control I J S L → R := Sum.elim Y (fun p => Z p.1 p.2)
  have ho (a : S) : C.test X a=(C.tree a).projection F M := ht a
  have h₁ : axis (main X) = F := he
  have h₂ : socket (main X) = C.frame.outputAt F M := hg
  have hv : C.Valid X := by
    refine ⟨hy.toValid,fun a => (hz a).toValid,?_,?_⟩
    · intro a
      rw [h₁,h₂,ho]
      exact (C.tree a).writes hf.toFamily hm
    · intro a j hj
      rw [h₂,ho]
      exact ha.last hf.toFamily hm hj
  refine ⟨X,⟨hv,⟨M,hy,?_,?_⟩,fun a => ⟨N a,hz a⟩,?_⟩,h₁,h₂,ho⟩
  · rwa [h₁]
  · rw [h₁]
    exact ho
  · rw [C.loss_sum,show C.frame.loss D (main X)=0 from hy.full,zero_add]
    exact sum_eq_zero fun a _ => (hz a).full

end BoundaryDomains.Free
