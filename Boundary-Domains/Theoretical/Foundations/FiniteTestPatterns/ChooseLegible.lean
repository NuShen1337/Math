import Statement.Foundations.FiniteTestPatterns.ChosenInput
import Theoretical.Foundations.FiniteTestPrinting.BlockTest

/-! # The selector of a bounded equation requires only a fixed finite lookup -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

theorem Legible.switches [Fintype I] {C : BlockInput A V J W} (h : Legible C)
    {c : ∀ a, J a → Option I}
    (hc : Known (extend (base C.word)) (fun x => c x.1 (C.read x.1 x.2))) :
    Legible (C.switches c) := by
  refine ⟨h.1,?_⟩
  rintro (a|u) (b|v)
  · apply (h.2 a b).ext
    intro d
    simp only [BlockInput.switches,Stencil.switched,BlockInput.read,Sum.map_inl,Sum.inl.injEq]
  · exact (Test.bool false).ext (fun _ => by simp [BlockInput.switches,Stencil.switched])
  · exact (Test.bool false).ext (fun _ => by simp [BlockInput.switches,Stencil.switched])
  · let S := extend (extend (base C.word))
    have hr : Pull (extend (base C.word)) S (fun x => (x.1.1,x.2)) :=
      (Pull.up.comp Pull.up).pair Quick.index
    apply ((hc.up.map (fun i => Switched.sign i u)).eq
      ((hc.comp hr).map (fun i => Switched.sign i v))).ext
    intro d
    simp only [BlockInput.switches,Stencil.switched,BlockInput.read,Sum.map_inr,Sum.inr.injEq]

end BoundaryDomains.Bounded
