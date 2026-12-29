import Theoretical.Foundations.AdaptiveQueries.RankThresholds

/-! # Exact order value from at most a logarithmic number of adaptive probes -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset

open Effective

theorem rank_queries (real : Bool) (T : Graph) {d : ℕ} (hd : 0 < d) {z : ℚ} (hz : 0 ≤ z)
    (read : ℕ → Bool)
    (h : ∀ k ≤ T.n*d, read k = true ↔ ZeroExists (formula real T d z ((k:ℚ)/d))) :
    let fuel := Nat.clog 2 (T.n*d+1)
    let result := rankProbes read (T.n*d) fuel 0
    result.1 = largestAccepted (T.n*d) read ∧
    result.2.length ≤ fuel ∧ (∀ k ∈ result.2, 0 < k ∧ k ≤ T.n*d) ∧
    (result.1:ℝ)/d = optimum (field real) T.G.Adj d z ∧
    ∃ P : Table (Fin T.n) d, Fits (field real) T.G.Adj z P ∧ score P = (result.1:ℝ)/d ∧
      ∀ v i j, IsAlgebraic ℚ (P v i j).re ∧ IsAlgebraic ℚ (P v i j).im := by
  intro fuel result
  have hor (k : ℕ) (hk : k ≤ T.n*d) := (h k hk).trans (integer_formula real T hd hz k)
  have hu := peak_top real T d hz
  obtain ⟨hr,hc,ha⟩ := adaptive_rank hu hor
  have hv : (result.1:ℝ)/d = optimum (field real) T.G.Adj d z := by
    rw [optimum_eq_peakRank _ _ _ (show 0 ≤ (z:ℝ) by exact_mod_cast hz)]
    exact congrArg (fun n : ℕ => (n:ℝ)/d) hr
  obtain ⟨P,hp,hq,hb⟩ := sample_order real T hd hz
  exact ⟨hr.trans (parallel_rank hu hor).symm,hc,ha,hv,P,hp,hq.trans hv.symm,hb⟩

end BoundaryDomains.FiniteTest
