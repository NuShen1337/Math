import Theoretical.Foundations.FiniteTestPrinting.CoreTest
import Statement.Foundations.FiniteTestIncidence.LocalControl

/-! # Equality of trial numbers before and after substitution -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

include h hf hx hy

theorem Legible.trial (a b : Trial r) :
    Test S (fun d =>
      liftTrial (C.plan (f d)) r (C.read (f d) (x d)) a =
      liftTrial (C.plan (f d)) r (C.read (f d) (y d)) b) := by
  rcases a with a|i|⟨i,s⟩ <;> rcases b with b|k|⟨k,t⟩ <;>
    simp only [liftTrial,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
      same_copy,Prod.mk.injEq]
  · exact Known.const a b
  all_goals first
    | exact ((h.same_index hf hx hy).and (Known.const _ _)).and (Known.const _ _)
    | exact (h.same_index hf hx hy).and (Known.const _ _)
    | exact (Test.bool false).ext (fun _ => by simp)

theorem Legible.host (a b : Option (Trial r)) :
    Test S (fun d =>
      liftHost (C.plan (f d)) r (C.read (f d) (x d)) a =
      liftHost (C.plan (f d)) r (C.read (f d) (y d)) b) := by
  cases a <;> cases b <;> simp only [liftHost,Option.map_none,Option.map_some,
    Option.some.injEq]
  · exact (Test.bool true).ext (fun _ => by simp)
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact h.trial hf hx hy r _ _

end BoundaryDomains.Bounded
