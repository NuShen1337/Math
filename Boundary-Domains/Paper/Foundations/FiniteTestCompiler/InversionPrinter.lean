import Theoretical.Foundations.FiniteTestCompiler.SiteAccess
import Theoretical.Foundations.FiniteTestCompiler.InputOrdinal
import Paper.Foundations.FiniteTestPrinting.BlockPrinter
import Theoretical.Foundations.FiniteTestTemplates.PickEquation

/-! # A timed printer for every inversion instance and any fixed local shape -/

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

theorem inversion_printer {I U : Type} [Fintype I] [Fintype U] (r : I → Row (Port ⊕ U)) :
    ∃ g : Inversion → Graph, Transduces inversionCode (fun p => graphCode (g p)) ∧
      ∀ p, ∃ e : GlobalGraph (columns p.clause r) ≃ Fin (g p).n,
        label (undirected (globalEdge (columns p.clause r)) (global_irrefl _)) e = g p := by
  choose index hi using ordinal_system
  let C : BlockInput Inversion (fun p => Registers (Fin p.vars) (Fin p.count) U)
      TestsOf (Port ⊕ U) :=
    ⟨inversionCode,fun p => ⟨.inr none,attach p.clause,covers_registers p.clause⟩,index⟩
  have h : Legible C := by
    refine ⟨quick_tests,fun a b => ?_⟩
    exact wire_access (C := C) hi
      (Pull.up.comp Pull.up) Quick.index.up Quick.index a b
  exact block_printer C h r

end BoundaryDomains.Bounded
