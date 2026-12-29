import Theoretical.Foundations.SingleCharge.EdgeOrientation
import Paper.Foundations.Packing.Commuting

/-! # The commuting value, finite comparison and both graph limits with one charge per edge -/

noncomputable section
namespace BoundaryDomains.Pricing

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {E : V → V → Prop} {d : ℕ}

theorem graph_price (G : SimpleGraph V) :
    ∃ E : V → V → Prop, (∀ x y, G.Adj x y ↔ E x y ∨ E y x) ∧
      (∀ x y, E x y → ¬ E y x) ∧
      (∀ d, ∀ P : Table V d, traceError G.Adj P = 2 * traceError E P) ∧
      (∀ l, 1 ≤ l → sSup (commutingRewards E l) = (G.indepNum:ℝ)) ∧
      (∀ l, 0 < l → soft .complex G.Adj ≤ beta E l ∧
        beta E l ≤ envelope .complex G.Adj (Real.sqrt (1/l))) ∧
      Tendsto (beta E) atTop (𝓝 (soft .complex G.Adj)) ∧
      Tendsto (traceValue G.Adj) (𝓝[>] 0) (𝓝 (soft .complex G.Adj)) ∧
      Tendsto (envelope .complex G.Adj) (𝓝[>] 0) (𝓝 (soft .complex G.Adj)) := by
  obtain ⟨E,he,ha⟩ := choose_orientation G
  have h := same_envelope he .complex
  have hs : soft .complex E = soft .complex G.Adj := by rw [soft,soft,h]
  refine ⟨E,he,ha,fun _ => double_edges he ha,fun _ hl => commuting_beta he hl,
    fun _ hl => ?_,?_,traceValue_tendsto _,envelope_tendsto _ _⟩
  · rw [← hs,← h]
    exact price_bounds _ hl
  · rw [← hs]
    exact beta_tendsto _

end BoundaryDomains.Pricing
