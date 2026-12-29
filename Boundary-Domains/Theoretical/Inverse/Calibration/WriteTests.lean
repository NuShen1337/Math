import Theoretical.Inverse.Calibration.PinHierarchy

/-! # The prescribed full columns satisfy every calibration edge -/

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

variable [Fintype J] [Algebra ℂ R] {C : Layout I J S L}

omit [Fintype J] in
theorem Tree.writes (a : Tree f) (hf : Family F) (hm : f.Maps F M) :
    a.Obeys F (f.outputAt F M) (a.projection F M) := by
  intro i
  exact (a.hit hf hm).mpr (a.written hf hm i)

theorem Layout.Agreement.last (h : C.Agreement C.levels F M) (hf : Family F)
    (hm : C.frame.Maps F M) {a : S} {j : J} (he : C.pin a=some j) :
    C.frame.outputAt F M j true * (C.tree a).projection F M = 0 := by
  have hl : C.depth j < C.levels :=
    Nat.lt_succ_of_le (le_sup (f:=C.depth) (mem_univ j))
  obtain ⟨hs,ht⟩ := C.ends _ _ he
  rw [(C.tree a).hit hf hm,Frame.outputAt,h _ _ he hl]
  exact (C.tree a).final_edge hf hm hs ht

end BoundaryDomains.Free
