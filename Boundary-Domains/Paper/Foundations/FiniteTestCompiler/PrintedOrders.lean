import Paper.Foundations.FiniteTestCompiler.ReplicaPrinter

/-! # An effective graph construction preserving the strict and limiting thresholds -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

set_option synthInstance.maxSize 2048

theorem graph_algorithm :
    ∃ g : Inversion → Graph, Transduces inversionCode (fun p => graphCode (g p)) ∧
      ∀ p, hardScores p (g p) := by
  obtain ⟨g,hg,he⟩ := replica_printer
  exact ⟨g,hg,fun p => replica_scores (he p)⟩

end BoundaryDomains.Bounded
