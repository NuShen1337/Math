import Theoretical.Foundations.FiniteTestPrinting.WeightTest
import Theoretical.Foundations.FiniteTestPrinting.LabelTest

/-! # Testing equality of printed names even when many blocks share ports -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

variable [Fintype I]

include h hf hx hy

theorem Legible.location (hu : Quick S u) (hv : Quick S v) (a b : Address r) :
    Test S (fun d =>
      Template.location (C.plan (f d)) r (C.read (f d) (x d)) (shade I (J (f d)) (u d)) a =
      Template.location (C.plan (f d)) r (C.read (f d) (y d)) (shade I (J (f d)) (v d)) b) := by
  rcases a with a|⟨i,s⟩ <;> rcases b with b|⟨k,t⟩ <;>
    simp only [Template.location,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq]
  · apply Test.and _ (h.single hf hx hy r a b)
    exact ((hu.mod (h.weight hf I)).eq (hv.mod (h.weight hf I))).ext (fun _ => by rw [Fin.ext_iff]; rfl)
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact ((h.same_index hf hx hy).and (Known.const i k)).and (Known.const s t)

end BoundaryDomains.Bounded
