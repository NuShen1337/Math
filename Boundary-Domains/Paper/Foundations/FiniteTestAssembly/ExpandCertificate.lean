import Paper.Foundations.FiniteTestAssembly.ExpandModels
import Paper.Inverse.Continuity.LightModels
import Paper.Foundations.FiniteTestAssembly.ExpandLimits
import Theoretical.Foundations.FiniteDecision.RelabelPrint

/-! # All semantic guarantees for the graph in the chosen numbering -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

open Effective Filter

set_option synthInstance.maxSize 2048

theorem assembled_certificate [Fintype J] [Fintype V] [Fintype I] {r : SectionRows L}
    (h : ∀ i, ∀ {d : ℕ} (X : Table (Wires L) d), (r i).value X = eval X (shorten L i))
    (e : GlobalGraph (sectionImage q L r) ≃ Fin n) (T : Graph)
    (he : label (undirected (globalEdge (sectionImage q L r)) (global_irrefl _)) e = T) :
    ∃ Q : ℕ, T.n = 11*Q ∧
      (∀ F d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/32768 → optimum F T.G.Adj d z ≤ Q) ∧
      (∀ m, 0 < m → HasModel .complex (family q L) m →
        optimum .complex T.G.Adj (11*m) 0 = Q) ∧
      (∀ F, F = .real ∨ F = .complex → ∀ d, 0 < d → Q ≤ optimum F T.G.Adj d 0 →
        ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (family q L) m) ∧
      (Q ≤ soft .complex T.G.Adj → ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
        ∃ X : V → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
          ∀ j, Tracial.polynomial X (family q L j) = 0) := by
  subst T
  let R := sectionImage q L r
  refine ⟨globalQuota R,((Fintype.card_congr e).trans (Fintype.card_fin _)).symm.trans
    (global_size R),?_,?_,?_,?_⟩
  · intro F d hd z hz ht
    rw [label_optimum,undirected_optimum]
    exact global_cap F R hd hz ht
  · intro m hm hs
    rw [label_optimum,undirected_optimum]
    exact assembled_model q L h hm hs
  · intro F hF d hd hs
    rw [label_optimum,undirected_optimum] at hs
    exact model_from_assembly q L h hF hd hs
  · intro hs
    have hh (d : ℕ) (z : ℝ) :
        optimum .complex (undirected (globalEdge R) (global_irrefl R)).Adj d z =
          optimum .complex (globalEdge R) d z := undirected_optimum _ _ _ _ _
    rw [label_soft,(same_endpoints hh).2] at hs
    exact assembled_trace q L h hs

end BoundaryDomains.Template
