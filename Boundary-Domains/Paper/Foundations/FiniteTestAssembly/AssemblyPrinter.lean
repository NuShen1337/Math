import Theoretical.Foundations.FiniteTestAssembly.ExpandLegible
import Paper.Foundations.FiniteTestAssembly.ExpandCertificate
import Paper.Foundations.FiniteDecision.ExplicitRows
import Paper.Foundations.FiniteTestPrinting.BlockPrinter

/-! # A uniform polynomial construction for every fixed finite system of equations -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

open Effective Filter
open FiniteTest hiding Test

set_option synthInstance.maxSize 2048

theorem assembly_printer [∀ a, Fintype (V a)] [Fintype I] [Fintype W]
    (C : BlockInput A V J W) (h : Legible C) (L : I → Expr W) :
    ∃ g : A → Graph, Transduces C.word (fun a => graphCode (g a)) ∧
      ∀ a, ∃ q : ℕ, (g a).n = 11*q ∧
        (∀ F d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/32768 → optimum F (g a).G.Adj d z ≤ q) ∧
        (∀ m, 0 < m → HasModel .complex (family (C.plan a) L) m →
          optimum .complex (g a).G.Adj (11*m) 0 = q) ∧
        (∀ F, F = .real ∨ F = .complex → ∀ d, 0 < d → q ≤ optimum F (g a).G.Adj d 0 →
          ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (family (C.plan a) L) m) ∧
        (q ≤ soft .complex (g a).G.Adj → ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
          ∃ X : V a → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
            ∀ j, Tracial.polynomial X (family (C.plan a) L j) = 0) := by
  obtain ⟨r,_,hr⟩ := written_rows L
  obtain ⟨g,hg,he⟩ := block_printer (C.withLinks (Links L)) (h.withLinks _) r
  refine ⟨g,hg,fun a => ?_⟩
  obtain ⟨e,he⟩ := he a
  exact assembled_certificate (C.plan a) L hr e (g a) he

end BoundaryDomains.Bounded
