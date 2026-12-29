import Statement.Foundations.FiniteTestPrinting.BlockInput
import Statement.Foundations.FiniteTestIncidence.LocalSharp

/-! # Mixed-radix coordinates for candidate names -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable [Fintype I] [Fintype W]

def shade (I K : Type) [Fintype I] [Fintype K] (i : ℕ) : Fin (primaryWeight (K × I)) :=
  ⟨i % primaryWeight (K × I),Nat.mod_lt _ (by unfold primaryWeight; positivity)⟩

def letterAt (r : I → Row W) (i : ℕ) : Address r :=
  (Fintype.equivFin (Address r)).symm
    ⟨i % Fintype.card (Address r), Nat.mod_lt _ (Fintype.card_pos_iff.mpr
      ⟨.inl (.inl none,.inr 0)⟩)⟩

def capacity (r : I → Row W) (K : Type) [Fintype K] :=
  (primaryWeight (K × I) * Fintype.card K) * Fintype.card (Address r)

def BlockInput.vertex (C : BlockInput A V J W) (r : I → Row W) (a : A) (i : ℕ) :
    GlobalGraph (batch (C.plan a) r) :=
  let b := i / Fintype.card (Address r)
  location (C.plan a) r (C.read a b) (shade I (J a) (b / Fintype.card (J a))) (letterAt r i)

end BoundaryDomains.Bounded
