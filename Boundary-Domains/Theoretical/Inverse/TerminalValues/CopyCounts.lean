import Theoretical.Inverse.TerminalValues.GraphNames
import Theoretical.Inverse.TerminalValues.CopyIdentity
import Theoretical.Inverse.TerminalValues.CopyDominates

/-! # Attained maxima for the ordinary graph and the weighted name table -/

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

variable [Fintype J] [Fintype S] [Fintype L] [Fintype V]
variable {A : Terminals I J S V} {B : ℕ} {H : SimpleGraph (A.Copies C B)}

theorem Terminals.from_copies (D : Scale R)
    (he : ∀ x y, H.Adj x y ↔ A.arc C B x y ∨ A.arc C B y x)
    {x : ℝ} (hx : x ∈ values D.tr H.Adj) :
    ∃ X Z, C.Valid X ∧ Packed A.graph.Adj Z ∧ A.contactsOK C X Z ∧
      x ≤ B*C.fee (fun u => D.tr (X u)) + A.fee (fun i => D.tr (Z i)) := by
  obtain ⟨U,hu,rfl⟩ := hx
  obtain ⟨T,ht,hv⟩ := D.select (A.name C B) (E:=A.relation C) ((Packed.symmetrize he).mp hu)
  obtain ⟨hc,hg,hn⟩ := (A.packed _ T).mp ht
  exact ⟨_,_,hc,hg,hn,hv.trans_eq (A.count C B (fun i => D.tr (T i)))⟩

theorem Terminals.to_copies (D : Scale R)
    (he : ∀ x y, H.Adj x y ↔ A.arc C B x y ∨ A.arc C B y x) {Z : V → R}
    (hc : C.Valid X) (hz : Packed A.graph.Adj Z) (ha : A.contactsOK C X Z) :
    B*C.fee (fun u => D.tr (X u)) + A.fee (fun i => D.tr (Z i)) ∈ values D.tr H.Adj := by
  let T : Node I J S L V → R := Sum.elim X Z
  have ht : Packed (A.relation C) T := (A.packed _ T).mpr ⟨hc,hz,ha⟩
  exact ⟨T ∘ A.name C B,(Packed.symmetrize he).mpr ⟨fun i => ht.proj _,
    fun _ _ h => ht.edge _ _ h⟩,A.count C B (fun i => D.tr (T i))⟩

end BoundaryDomains.Free
