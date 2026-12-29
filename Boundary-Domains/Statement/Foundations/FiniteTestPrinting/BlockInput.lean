import Statement.Foundations.FiniteTestIncidence.Stencil
import Statement.Foundations.FiniteTestLoops.LoopFrame

/-! # Uniform access to the wiring of a fixed finite template -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

structure BlockInput (A : Type) (V J : A → Type) (W : Type) [∀ a, Fintype (J a)] where
  word : A → List Bool
  plan : ∀ a, Stencil (V a) (J a) W
  index : ∀ a, J a ≃ Fin (Fintype.card (J a))

def BlockInput.read (C : BlockInput A V J W) (a : A) (i : ℕ) : J a :=
  (C.index a).symm ⟨i % Fintype.card (J a), Nat.mod_lt _ (Fintype.card_pos_iff.mpr
    ⟨(C.plan a).first⟩)⟩

def Legible (C : BlockInput A V J W) : Prop :=
  Quick (base C.word) (fun a => Fintype.card (J a)) ∧
  ∀ w z, Test (extend (extend (base C.word))) (fun x =>
    (C.plan x.1.1).wire (C.read x.1.1 x.1.2) w =
      (C.plan x.1.1).wire (C.read x.1.1 x.2) z)

end BoundaryDomains.Bounded
