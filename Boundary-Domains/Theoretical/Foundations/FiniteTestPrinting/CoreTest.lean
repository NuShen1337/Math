import Theoretical.Foundations.FiniteTestPrinting.BlockTest
import Theoretical.Foundations.FiniteTestIncidence.CopyIndex

/-! # Core names share exactly the registers identified by the input -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

include h hf hx hy

theorem Legible.core (a b : Core r) :
    Test S (fun d =>
      liftCore (C.plan (f d)) r (C.read (f d) (x d)) a =
      liftCore (C.plan (f d)) r (C.read (f d) (y d)) b) := by
  rcases a with a|w|i <;> rcases b with b|z|k <;>
    simp only [liftCore,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,same_copy]
  · exact Known.const a b
  all_goals first
    | exact h.matches hf hx hy _ _
    | exact (h.same_index hf hx hy).and (Known.const _ _)
    | exact (Test.bool false).ext (fun _ => by simp)

end BoundaryDomains.Bounded
