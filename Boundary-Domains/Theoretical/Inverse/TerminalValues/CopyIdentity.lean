import Statement.Inverse.TerminalValues.CopyNames

/-! # Occurrence counts recover the original clique and terminal weights -/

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

omit [Fintype S] [Fintype L] [Fintype V] in
theorem Frame.count (f : Frame I J) (x : Label I J → ℝ) :
    (∑ a : f.Occ, x (f.label a)) = f.score x := by
  rw [Fintype.sum_sum_type,Frame.score]
  congr 1
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_sum_type,points]
  exact congrArg (_ + ·) (Finset.sum_attach (f.rest j) (fun i => x (.inl i)))

omit [Fintype V] in
theorem Layout.count (C : Layout I J S L) (x : Control I J S L → ℝ) :
    (∑ a : C.Occ, x (C.label a)) = C.fee x := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,fee]
  exact congrArg₂ (·+·) (C.frame.count (main x))
    (sum_congr rfl fun a _ => (C.aux a).count (side x a))

theorem Terminals.count (A : Terminals I J S V) (C : Layout I J S L) (B : ℕ)
    (x : Node I J S L V → ℝ) :
    (∑ a : A.Copies C B, x (A.name C B a)) =
      B * C.fee (x ∘ Sum.inl) + A.fee (x ∘ Sum.inr) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma,fee]
  change (∑ _ : Fin B, ∑ a : C.Occ, (x ∘ Sum.inl) (C.label a)) +
    (∑ i, ∑ _ : Fin (A.weights i), x (.inr i)) = _
  rw [← C.count (x ∘ Sum.inl)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Function.comp_apply]

end BoundaryDomains.Free
