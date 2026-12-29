import Paper.Foundations.FiniteTestTemplates.TemplateLimit
import Paper.Foundations.FiniteDecision.FixedOrders

/-! # The exact and limiting tests for the replicated incidence relation -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

set_option synthInstance.maxSize 2048

variable [Fintype V] [Fintype J] (q : J → Clause V) {r : FixedRows}

theorem template_orders (h : Realizes r)
    (H : SimpleGraph (GlobalGraph (columns q r)))
    (he : ∀ x y, H.Adj x y ↔ globalEdge (columns q r) x y ∨ globalEdge (columns q r) y x) :
    let t := (Fintype.card (GlobalGraph (columns q r)):ℝ) / 11
    (∀ d, 0 < d →
      (t ≤ optimum .complex H.Adj d 0 ↔ Solvable q ∧ 11 ∣ d) ∧
      (t ≤ optimum .real H.Adj d 0 ↔ Solvable q ∧ 22 ∣ d)) ∧
    (¬Solvable q → soft .complex H.Adj < t) := by
  have hi : H = undirected (globalEdge (columns q r)) (global_irrefl _) := by
    ext x y
    exact he x y
  subst H
  let K := undirected (globalEdge (columns q r)) (global_irrefl _)
  have hs : globalQuota (columns q r) ≤ soft .complex K.Adj → Solvable q := by
    have ha (d : ℕ) (z : ℝ) :
        optimum .complex K.Adj d z = optimum .complex (globalEdge (columns q r)) d z :=
      undirected_optimum _ _ _ _ _
    rw [(same_endpoints ha).2]
    exact at_limit q h
  dsimp only
  rw [threshold_ratio (global_size _)]
  refine ⟨fun d hd => threshold_orders (H := K) hs ?_ ?_ hd,fun hn => lt_of_not_ge (mt hs hn)⟩
  · unfold K
    rw [undirected_optimum]
    exact template_scalar q h
  · intro F hF d hd
    unfold K
    rw [undirected_optimum]
    exact model_from_layout q h hF hd

end BoundaryDomains.Template
