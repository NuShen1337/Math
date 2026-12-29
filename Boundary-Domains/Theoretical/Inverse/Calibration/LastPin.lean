import Theoretical.Inverse.Calibration.TestEdge

/-! # The rank price of imposing a final edge -/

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

theorem Layout.Near.restrict (h : C.Near D δ b X F M) (hv : C.Valid X)
    (hb : 0 ≤ b) {a : S} {j : J} (he : C.pin a = some j) :
    D.Close (107*δ+(Fintype.card I+1:ℝ)*b) (M j) ((C.tree a).joinMap F M j) := by
  obtain ⟨E,hE,hs,ht,hu⟩ := h.hold hv hb a
  have hw := (h.graphs j true).cross (hv.last a j he)
  have hh : D.rk (C.frame.outputAt F M j true * E) ≤ b := by
    rw [← hs,← mul_assoc]
    exact (D.rank_right _ _).trans hw
  obtain ⟨G,hg,hf,hl,hm⟩ := D.constrain hE hh
  have hx : (C.tree a).Obeys F (C.frame.outputAt F M) G := by
    intro i
    rw [← hf,← mul_assoc,ht i,zero_mul]
  obtain ⟨hn,ho⟩ := C.ends _ _ he
  exact ((C.tree a).charge h.balanced h.maps hn ho hg hx hl).weak
    (by linarith [(h.trial a (C.frame.src j)).1])

theorem Layout.Near.sign (h : C.Near D δ b X F M) [StarModule ℂ R] (hv : C.Valid X)
    (hb : 0 ≤ b) (a : S) :
    D.Close (107*δ+2*Fintype.card I*b) (C.test X a) ((C.tree a).projection F M) := by
  obtain ⟨E,hE,hs,ht,hu⟩ := h.hold hv hb a
  have ho := D.overlap (hv.test_proj a) ((C.tree a).proj h.balanced.toFamily h.maps) hE hs
    ((C.tree a).contains h.balanced h.maps ht)
  refine ho.weak ?_
  rw [(C.tree a).amount D h.balanced.toFamily h.maps]
  linarith [(h.trial a (C.tree a).base).1]

end BoundaryDomains.Free
