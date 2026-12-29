import Theoretical.Foundations.FiniteDecision.RelabelPrint
import Theoretical.Foundations.FiniteDecision.EnumerationBounds
import Paper.Foundations.FiniteDecision.FixedOrders

/-! # The same printed graph works over both fields -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Effective

theorem any_numbering (p : Inversion) (r : Rows p) (H : SimpleGraph (GlobalGraph r))
    (hw : ∀ j, List.ofFn (r j).word = ((rows (presentation p.clause)).get j).letters)
    (he : ∀ x y, H.Adj x y ↔ globalEdge r x y ∨ globalEdge r y x)
    (e : GlobalGraph r ≃ Fin n) : ∃ T, Printed p T :=
  ⟨label H e,r,H,e,hw,he,rfl⟩

theorem print_exists (p : Inversion) : ∃ T, Printed p T := by
  obtain ⟨r,H,hw,he,_⟩ := fixed_orders p.clause
  exact any_numbering p r H hw he (Fintype.equivFin _)

theorem printed_orders {p : Inversion} {T : Graph} (h : Printed p T) :
    hardLengths p T ∧ hardScores p T ∧ ∀ real, reachesRatio real T ↔ yesInversion p := by
  obtain ⟨r,H,hw,he,hc,_,_,hs,hl⟩ := fixed_orders p.clause
  obtain ⟨r',K,e,hw',he',ht⟩ := h
  obtain rfl := rows_unique (p := p) hw hw'
  obtain rfl := layout_unique (p := p) r he he'
  have hu := numbered_scores (p := p) (r := r) (H := H) e hs hl
  rw [ht] at hu
  refine ⟨bounded_print ?_,hu,ratio_iff hu⟩
  rwa [← (Fintype.card_congr e).trans (Fintype.card_fin _)]

end BoundaryDomains.FiniteTest
