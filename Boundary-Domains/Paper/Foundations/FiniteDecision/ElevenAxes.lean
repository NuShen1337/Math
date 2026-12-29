import Theoretical.Foundations.FiniteDecision.ElevenQuota
import Paper.Foundations.FiniteDecision.ExplicitRows
import Paper.Foundations.FiniteDecision.ReadUnitaries
import Paper.Foundations.FiniteDecision.ScalarWrite
import Paper.Foundations.FiniteDecision.ShortLimits
import Paper.Inverse.Continuity.LightModels

/-! # Exact eleven-axis compilation with real and complex readout -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Filter

variable [Fintype J] [Fintype V]

omit [Fintype V] in
theorem short_count (f : J → Expr V) :
    (rows f).length ≤ budget f := by
  refine (short_size f).trans (Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) 1)
  unfold equationCost
  omega

theorem eleven_axes (f : J → Expr V) :
    ∃ p : Fin (rows f).length → Row (Wires f), ∃ H : SimpleGraph (GlobalGraph p),
      (∀ j, List.ofFn (p j).word = ((rows f).get j).letters) ∧
      (∀ u v, H.Adj u v ↔ globalEdge p u v ∨ globalEdge p v u) ∧
      Fintype.card (GlobalGraph p) = 11 * globalQuota p ∧
      globalQuota p ≤ quotaBound (Fintype.card V) (budget f) ∧
      (∀ F d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/32768 → optimum F H.Adj d z ≤ globalQuota p) ∧
      (∀ m, 0 < m → HasModel .complex f m →
        optimum .complex H.Adj (11*m) 0 = globalQuota p) ∧
      (∀ F, F = .real ∨ F = .complex → ∀ d, 0 < d → globalQuota p ≤ optimum F H.Adj d 0 →
        ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F f m) ∧
      (globalQuota p ≤ soft .complex H.Adj → ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
        ∃ X : V → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
          ∀ j, Tracial.polynomial X (f j) = 0) := by
  obtain ⟨p,hw,h⟩ := written_rows f
  let H := undirected (globalEdge p) (global_irrefl p)
  have he (F : Coeff) (d : ℕ) (z : ℝ) :
      optimum F H.Adj d z = optimum F (globalEdge p) d z :=
    undirected_optimum F _ _ _ _
  refine ⟨p,H,hw,fun _ _ => Iff.rfl,global_size p,quota_bound p (wire_count f) (by
    rw [Fintype.card_fin];exact short_count f),?_,?_,?_,?_⟩
  · intro F d hd z hz ht
    rw [he]
    exact global_cap F p hd hz ht
  · intro m hm hs
    rw [he]
    exact write_model f h hm hs
  · intro F hF d hd hs
    rw [he] at hs
    exact read_model f h hF hd hs
  · intro hs
    rw [(same_endpoints (he .complex)).2] at hs
    exact limit_model f h hs

end BoundaryDomains.FiniteTest
