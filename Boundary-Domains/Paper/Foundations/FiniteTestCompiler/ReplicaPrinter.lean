import Paper.Foundations.FiniteTestCompiler.TemplateRatio
import Paper.Foundations.FiniteTestCompiler.InversionPrinter
import Statement.Foundations.FiniteTestCompiler.ReplicaOutput

/-! # Reading any numbering of the printed four-law template -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

open Compiler Short

set_option synthInstance.maxSize 2048

theorem replica_printer :
    ∃ g : Inversion → Graph, Transduces inversionCode (fun p => graphCode (g p)) ∧
      ∀ p, ReplicaOutput p (g p) := by
  obtain ⟨r,hw,_⟩ := written_rows laws
  obtain ⟨g,hg,he⟩ := inversion_printer r
  refine ⟨g,hg,fun p => ?_⟩
  obtain ⟨e,he⟩ := he p
  exact ⟨r,undirected _ (global_irrefl _),e,hw,fun _ _ => Iff.rfl,he⟩

theorem replica_scores {p : Inversion} {T : Graph} (h : ReplicaOutput p T) :
    hardScores p T := by
  obtain ⟨r,H,e,hw,he,ht⟩ := h
  obtain ⟨r',hw',hv⟩ := written_rows laws
  have hr : r' = r := funext fun i => row_identity_of_lists ((hw' i).trans (hw i).symm)
  subst r'
  have hi : H = undirected (globalEdge (columns p.clause r)) (global_irrefl _) := by
    ext x y
    exact he x y
  subst H
  have hu := labelled_tests p (r := r) hv e
  rwa [ht] at hu

end BoundaryDomains.Bounded
