import Statement.Inverse.TerminalValues.IdealBonus
import Theoretical.Inverse.TerminalValues.ControlPacked
import Theoretical.Inverse.Dimension.CornerRules

/-! # Symmetrizing the occurrence relation gives a finite simple graph -/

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

variable {A : Terminals I J S V} {B : ℕ}

theorem Terminals.irrefl (A : Terminals I J S V) (C : Layout I J S L)
    (x : Node I J S L V) : ¬ A.relation C x x := by
  cases x with
  | inl u => exact C.no_loop u
  | inr v => exact A.graph.loopless.irrefl v

theorem Terminals.unweighted (A : Terminals I J S V) (C : Layout I J S L) (B : ℕ) :
    ∃ H : SimpleGraph (A.Copies C B), ∀ x y, H.Adj x y ↔ A.arc C B x y ∨ A.arc C B y x := by
  exact ⟨⟨fun x y => A.arc C B x y ∨ A.arc C B y x,⟨fun _ _ h => Or.symm h⟩,
    ⟨fun x h => A.irrefl C (A.name C B x) (h.elim id id)⟩⟩,fun _ _ => Iff.rfl⟩

theorem Packed.symmetrize {H : SimpleGraph (A.Copies C B)}
    (he : ∀ x y, H.Adj x y ↔ A.arc C B x y ∨ A.arc C B y x)
    {U : A.Copies C B → R} : Packed H.Adj U ↔ Packed (A.arc C B) U := by
  exact ⟨fun h => ⟨h.proj,fun x y e => h.edge x y ((he _ _).mpr (Or.inl e))⟩,
    fun h => ⟨h.proj,fun x y e => ((he _ _).mp e).elim (h.edge x y)
      (fun g => rev (h.proj _) (h.proj _) (h.edge _ _ g))⟩⟩

theorem Terminals.packed (A : Terminals I J S V) (C : Layout I J S L) (U : Node I J S L V → R) :
    Packed (A.relation C) U ↔ C.Valid (U ∘ Sum.inl) ∧ Packed A.graph.Adj (U ∘ Sum.inr) ∧
      A.contactsOK C (U ∘ Sum.inl) (U ∘ Sum.inr) := by
  rw [← C.packed]
  constructor
  · intro h
    exact ⟨⟨fun i => h.proj _,fun i j e => h.edge (.inl i) (.inl j) e⟩,
      ⟨fun i => h.proj _,fun i j e => h.edge (.inr i) (.inr j) e⟩,
      fun i u hu => h.edge (.inl _) (.inr i) ⟨u,hu,rfl⟩⟩
  · rintro ⟨hc,hv,he⟩
    constructor
    · rintro (i|v)
      · exact hc.proj _
      · exact hv.proj _
    · rintro (i|v) (j|w) h
      · exact hc.edge _ _ h
      · obtain ⟨u,hu,rfl⟩ := h
        exact he _ _ hu
      · exact False.elim h
      · exact hv.edge _ _ h

end BoundaryDomains.Free
