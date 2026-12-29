import Theoretical.Foundations.FiniteTestPrinting.HoldTest

/-! # Distinguishing sites inside shared components -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

include h hf hx hy

theorem Legible.site (a b : Node r) :
    Test S (fun d =>
      liftSite (C.plan (f d)) r (C.read (f d) (x d)) a =
      liftSite (C.plan (f d)) r (C.read (f d) (y d)) b) := by
  rcases a with ⟨a,i⟩|⟨u,s⟩ <;> rcases b with ⟨b,k⟩|⟨v,t⟩ <;>
    simp only [liftSite,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq]
  · exact (h.host hf hx hy r a b).and (Known.const i k)
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact (h.hold hf hx hy r u v).and (Known.const s t)

end BoundaryDomains.Bounded
