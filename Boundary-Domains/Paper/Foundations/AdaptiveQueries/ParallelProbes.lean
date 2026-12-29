import Theoretical.Foundations.FiniteTest.GridSearch
import Paper.Foundations.AdaptiveQueries.AdaptiveRank
import Paper.Foundations.RealInput.RealOrder

/-! # The full list of rank probes and its computable rational answer -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Effective

theorem parallel_ranks (real : Bool) (T : Graph) {d : ℕ} (hd : 0 < d) {z : ℚ} (hz : 0 ≤ z)
    (read : ℕ → Bool)
    (h : ∀ k ≤ T.n*d, read k = true ↔ ZeroExists (formula real T d z ((k:ℚ)/d))) :
    let asked := range (T.n*d+1)
    asked.card = T.n*d+1 ∧
    asked.filter (fun i => read i = true) = range (peakRank (field real) T.G.Adj z d+1) ∧
    (largestAccepted (T.n*d) read : ℝ)/d = optimum (field real) T.G.Adj d z := by
  intro asked
  refine ⟨card_range _,?_,?_⟩
  · ext k
    simp only [asked,mem_filter,mem_range,Nat.lt_succ_iff]
    exact ⟨fun ⟨hk,hr⟩ => ((h k hk).trans (integer_formula real T hd hz k)).mp hr,
      fun hk => ⟨hk.trans (peak_top real T d hz),
        ((h k (hk.trans (peak_top real T d hz))).trans (integer_formula real T hd hz k)).mpr hk⟩⟩
  · obtain ⟨eq,_,_,he,_⟩ := rank_queries real T hd hz read h
    rw [← eq]
    exact he

theorem order_value (h : RealInput.Ordinary) (real : Bool) :
    ∃ f : Order → ℚ, Run Zero f ∧
      ∀ (T : Graph) (d : ℕ) (z : ℚ), 0 < d → 0 ≤ z →
        (f (T,d,z) : ℝ) = optimum (field real) T.G.Adj d z := by
  exact finite_search (RealInput.real_decision h) real

end BoundaryDomains.FiniteTest
