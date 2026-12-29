import Theoretical.Foundations.FiniteTestPrinting.TrialTest

/-! # Equality for readers of registers and trials -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

include h hf hx hy

theorem Legible.hold (a b : Held r) :
    Test S (fun d =>
      liftHold (C.plan (f d)) r (C.read (f d) (x d)) a =
      liftHold (C.plan (f d)) r (C.read (f d) (y d)) b) := by
  rcases a with a|⟨i,s⟩ <;> rcases b with b|⟨k,t⟩ <;>
    simp only [liftHold,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq]
  · exact h.core hf hx hy r a b
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact (h.trial hf hx hy r i k).and (Known.const s t)

end BoundaryDomains.Bounded
