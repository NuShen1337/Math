import Theoretical.Foundations.Oracle.PiThreeLogic
import Statement.Foundations.EffectiveCuts.LabelledCut

/-! # Duality and second-level many-one reductions -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem HardPiTwo.negative (h : HardPiTwo p) (e : ∀ a, q a ↔ ¬p a) :
    HardSigmaTwo q := by
  intro f hf
  obtain ⟨g,hg,he⟩ := h (fun a => ¬f a) hf
  refine ⟨g,hg,fun a => ?_⟩
  rw [e,← he,not_not]

theorem CompletePiTwo.negative (h : CompletePiTwo p) :
    CompleteSigmaTwo (fun a => ¬p a) := by
  exact ⟨h.1.ext (fun _ => not_not.symm),h.2.negative (fun _ => Iff.rfl)⟩

theorem HardPiTwo.reduce {r : B → Prop} (h : HardPiTwo r)
    (hp : PiTwo p) (he : Computes Zero (fun z : A × A => z.1 = z.2)) :
    ManyOne p r := by
  obtain ⟨f,hf,hm⟩ := h (fun n => p (read n)) (hp.comp Run.decode)
  obtain ⟨g,hg,eg⟩ := he.number
  refine ⟨_,hf.comp hg,fun a => ?_⟩
  simpa only [eg] using hm (g a)

end BoundaryDomains.Effective
