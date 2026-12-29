import Theoretical.Foundations.FiniteTestLoops.LoopPrint

/-! # The running time counts executed operations at all positions -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem emitted {e w : A → List Bool} (h : Emit (base e) w) : Transduces e w := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := h
  obtain ⟨p,hp⟩ := Printer.runtime ⟨c,d⟩
  exact ⟨⟨c,d⟩,p,hp,run_eq hc hd⟩

end BoundaryDomains.Bounded
