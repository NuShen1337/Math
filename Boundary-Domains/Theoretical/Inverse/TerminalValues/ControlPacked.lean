import Theoretical.Inverse.TerminalValues.FramePacked
import Statement.Inverse.TerminalValues.ControlEdges

/-! # The only extra edges meet the designated private axis -/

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
variable [Fintype I] {C : Layout I J S L} {X : Control I J S L → R}

theorem Layout.no_loop (C : Layout I J S L) (x : Control I J S L) : ¬ C.edge x x := by
  rintro (⟨u,v,he,rfl,h⟩|⟨a,u,v,he,rfl,h⟩|⟨a,i,_,rfl,h⟩|⟨a,j,_,rfl,h⟩)
  · exact C.frame.no_loop u (by rwa [← Sum.inl.inj h] at he)
  · have ht := (Prod.mk.inj (Sum.inr.inj h)).2
    exact (C.aux a).no_loop u (by rwa [← ht] at he)
  · contradiction
  · contradiction

theorem Layout.packed (C : Layout I J S L) (X : Control I J S L → R) :
    Packed C.edge X ↔ C.Valid X := by
  constructor
  · intro h
    refine ⟨(C.frame.packed _).mp ⟨fun u => h.proj _,fun u v e =>
      h.edge _ _ (Or.inl ⟨u,v,e,rfl,rfl⟩)⟩,fun a =>
        ((C.aux a).packed _).mp ⟨fun u => h.proj _,fun u v e =>
          h.edge _ _ (Or.inr (Or.inl ⟨a,u,v,e,rfl,rfl⟩))⟩,?_,
        fun a j e => h.edge _ _ (Or.inr (Or.inr (Or.inr ⟨a,j,e,rfl,rfl⟩)))⟩
    intro a i
    by_cases he : i=(C.tree a).base
    · simp [Tree.check,he,(C.tree a).mem]
    rw [(C.tree a).check_at _ _ he]
    exact h.edge _ _ (Or.inr (Or.inr (Or.inl ⟨a,i,he,rfl,rfl⟩)))
  · intro h
    have hb := (C.frame.packed _).mpr h.base
    have hs a := ((C.aux a).packed _).mpr (h.extra a)
    constructor
    · rintro (u|⟨a,u⟩)
      · exact hb.proj u
      · exact (hs a).proj u
    · rintro _ _ (⟨u,v,he,rfl,rfl⟩|⟨a,u,v,he,rfl,rfl⟩|⟨a,i,hi,rfl,rfl⟩|⟨a,j,hj,rfl,rfl⟩)
      · exact hb.edge u v he
      · exact (hs a).edge u v he
      · have ht := h.checks a i
        rwa [(C.tree a).check_at _ i hi] at ht
      · exact h.last a j hj

end BoundaryDomains.Free
