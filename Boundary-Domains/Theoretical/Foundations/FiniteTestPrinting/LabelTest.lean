import Theoretical.Foundations.FiniteTestPrinting.HoldTest

/-! # Distinguishing the vertices in the control cliques -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

include h hf hx hy

theorem Legible.label (a b : Label r) :
    Test S (fun d =>
      liftLabel (C.plan (f d)) r (C.read (f d) (x d)) a =
      liftLabel (C.plan (f d)) r (C.read (f d) (y d)) b) := by
  rcases a with a|⟨u,s⟩ <;> rcases b with b|⟨v,t⟩ <;>
    simp only [liftLabel,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq]
  · exact h.host hf hx hy r a b
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact (h.hold hf hx hy r u v).and (Known.const s t)

theorem Legible.single (a b : SingleControl r) :
    Test S (fun d =>
      liftSingle (C.plan (f d)) r (C.read (f d) (x d)) a =
      liftSingle (C.plan (f d)) r (C.read (f d) (y d)) b) := by
  simp only [liftSingle,Prod.mk.injEq]
  exact (h.label hf hx hy r a.1 b.1).and (Known.const a.2 b.2)

end BoundaryDomains.Bounded
