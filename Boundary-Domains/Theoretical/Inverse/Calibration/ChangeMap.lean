import Theoretical.Inverse.Calibration.LastPin
import Theoretical.Inverse.Calibration.PathClosure

/-! # One layer of simultaneous pin corrections -/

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

variable [Fintype I] [Algebra ℂ R] {C : Layout I J S L} {X : Control I J S L → R}

theorem Layout.Near.replace (h : C.Near D δ b X F M) (hv : C.Valid X)
    (hd : 0 ≤ δ) (hb : 0 ≤ b) (k : ℕ) (j : J) :
    ∃ U, Between (F (C.frame.src j)) (F (C.frame.tgt j)) U ∧
      D.Close (107*δ+(Fintype.card I+1:ℝ)*b) (M j) U ∧
      (C.depth j < k → U=M j) ∧
      ∀ a, C.pin a=some j → C.depth j=k → U=(C.tree a).joinMap F M j := by
  by_cases he : ∃ a, C.pin a=some j ∧ C.depth j=k
  · obtain ⟨a,ha,ht⟩ := he
    obtain ⟨hs,hu⟩ := C.ends _ _ ha
    refine ⟨_,(C.tree a).pin h.balanced.toFamily h.maps hs hu,h.restrict hv hb ha,
      fun hl => (hl.ne ht).elim,?_⟩
    intro l hh _
    rw [C.uniquePin _ _ _ hh ha]
  · exact ⟨_,h.maps.move _,D.near _ (by positivity),fun _ => rfl,
      fun a ha ht => (he ⟨a,ha,ht⟩).elim⟩

theorem Layout.Near.next (h : C.Near D δ b X F M) (hv : C.Valid X)
    (hd : 0 ≤ δ) (hb : 0 ≤ b) (hi : C.Agreement k F M) :
    ∃ N, C.Near D δ (b+2*(107*δ+(Fintype.card I+1:ℝ)*b)) X F N ∧
      C.Agreement (k+1) F N := by
  choose N hn hc he ht using h.replace hv hd hb k
  refine ⟨N,⟨h.balanced,⟨hn⟩,fun i => (h.axes i).weak (le_add_of_nonneg_right (by positivity)),
    fun j s => (h.graphs j s).trans (port_change (hc j) _ _ _),h.trial⟩,
    C.update hi he (fun a j => ht j a)⟩

end BoundaryDomains.Free
