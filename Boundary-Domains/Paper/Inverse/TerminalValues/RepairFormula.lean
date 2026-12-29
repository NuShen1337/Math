import Paper.Inverse.TerminalValues.TerminalLimit

/-! # Both terminal formulas for a single unweighted graph -/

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

open Tracial Filter
variable [Fintype J] [Fintype S] [Fintype L] [Fintype V]

theorem terminal_formula (A : Terminals I J S V) (C : Layout I J S L) (hn : 4 ≤ Fintype.card I)
    (B : ℕ) (hb : C.cost*A.bill < B) :
    ∃ H : SimpleGraph (A.Copies C B), (∀ x y, H.Adj x y ↔ A.arc C B x y ∨ A.arc C B y x) ∧
      (∀ d, 0 < d → ∃ D : Scale (Square (Fintype.card I*d)), D.tr = matrixTr _ ∧
        IsGreatest (A.bonuses C D)
          (optimum .complex H.Adj (Fintype.card I*d) 0 - (B:ℝ)*controlSize J S L)) ∧
      (∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
        ∃ D : Scale (Tracial.Product w), (∀ X, D.tr X = (tau w X).re) ∧
          IsGreatest (A.bonuses C D) (soft .complex H.Adj - (B:ℝ)*controlSize J S L)) := by
  obtain ⟨H,he⟩ := A.unweighted C B
  exact ⟨H,he,fun _ hd => terminal_order hn hb he hd,terminal_limit hn hb he⟩

end BoundaryDomains.Free
