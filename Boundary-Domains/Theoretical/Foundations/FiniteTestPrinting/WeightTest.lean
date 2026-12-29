import Statement.Foundations.FiniteTestPrinting.BlockNumbers
import Theoretical.Foundations.FiniteTestPrinting.BlockTest

/-! # The repetition count and the constant alphabet -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

variable [Fintype I] [Fintype W]

theorem label_size : 0 < Fintype.card (Address r) :=
  Fintype.card_pos_iff.mpr ⟨.inl (.inl none,.inr 0)⟩

theorem letter_known (hx : Quick S x) : Known S (fun d => letterAt r (x d)) :=
  (hx.remainder (label_size r)).map (Fintype.equivFin (Address r)).symm

include h hf

omit [Fintype W] in
theorem Legible.weight (I : Type) [Fintype I] :
    Quick S (fun d => primaryWeight (J (f d) × I)) := by
  simp only [primaryWeight,Fintype.card_prod]
  exact (Quick.const _).mul ((Quick.const 1).add
    ((h.1.comp hf).mul (Quick.const (Fintype.card I))))

theorem Legible.volume :
    Quick S (fun d => capacity r (J (f d))) :=
  ((h.weight hf I).mul (h.1.comp hf)).mul (Quick.const (Fintype.card (Address r)))

end BoundaryDomains.Bounded
