import Paper.Inverse.EdgePhases.JoinPhase
import Paper.Inverse.PhaseBudget.ThreeBudgets

/-! # Two edge estimates and the inverse scale on the very same three graphs -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

open Filter Topology Asymptotics Forms

theorem calibrated_graphs :
    ∃ p : Test 1 1 718 → Row (Register 1 718),
    ∃ p₁ : Test unitCopies 2 718 → Row (Register 2 718),
    (∀ j, calibration (p j) = edgeWidth j) ∧
    (∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 1 718) n),
      (p j).value X = eval X (mainTests 1 1 j)) ∧
    (∀ j, calibration (p₁ j) = edgeWidth j) ∧
    (∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 2 718) n),
      (p₁ j).value X = eval X (mainTests unitCopies 2 j)) ∧
    let H := undirected _ (global_irrefl p)
    let H₁ := undirected _ (global_irrefl p₁)
    let Q := globalQuota p
    let B := globalQuota p₁
    let G := graphJoin H₁ (⊥ : SimpleGraph (Fin (B-1)))
    (∀ {I : Type} (s : Finset I) (u : I → ℕ),
      Set.Pairwise (s : Set I) (fun i j => Nat.Coprime (u i) (u j)) →
      (∀ i ∈ s, Nat.Coprime Order (u i)) → (∀ i ∈ s, 2 ≤ u i) →
      let d := ∏ i ∈ s, phaseOrder Order (u i)
      let M := ∏ i ∈ s, u i
      0 < d ∧ ∀ z : ℝ, 0 < z →
        (10*Real.pi / (Real.sqrt 30 * z) ≤ M ∨ Real.pi / (719 * Real.sqrt 8 * z) ≤ M) →
        (z ≤ 1/2^27 → optimum .complex H.Adj (11*d) z = Q ∧
          optimum .complex H₁.Adj (11*d) z = B) ∧
        (z ≤ 1/2^28 → optimum .complex G.Adj (11*d) z = B)) ∧
    FirstOrders H.Adj Q (1/2^27) ∧
    FirstOrders H₁.Adj B (1/2^27) ∧
    FirstOrders G.Adj B (1/2^28) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ r, 0 < r → r ≤ c →
      Tendsto (budgetWindow r) atTop (𝓝[>] 0) ∧
      ((fun D : ℕ => rate (budgetWindow r D)) ~[atTop]
        (fun D => 3*r^3 * Real.log (D:ℝ))) ∧
      FullInterval H.Adj Q (1/2^27) r ∧
      FullInterval H₁.Adj B (1/2^27) r ∧
      FullInterval G.Adj B (1/2^28) r := by
  obtain ⟨p,hw,hp⟩ := calibrated_rows 1 1
  obtain ⟨p₁,hw₁,hp₁⟩ := calibrated_rows unitCopies 2
  let H := undirected _ (global_irrefl p)
  let H₁ := undirected _ (global_irrefl p₁)
  have he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z :=
    fun F d z => undirected_optimum F _ _ d z
  have he₁ : ∀ F d z, optimum F H₁.Adj d z = optimum F (globalEdge p₁) d z :=
    fun F d z => undirected_optimum F _ _ d z
  refine ⟨p,p₁,hw,hp,hw₁,hp₁,?_,three_phase_budgets p hp H he p₁ hp₁ H₁ he₁⟩
  intro I s u hc ht hu
  have : Fact Order.Prime := ⟨Forms.characteristic_prime⟩
  have hpos : ∀ i ∈ s, 0 < u i := fun i hi => lt_of_lt_of_le (by decide) (hu i hi)
  have hM := Finset.prod_pos hpos
  have ha := product_periods s u hc ht hpos
  obtain ⟨ξ,hξ,-⟩ := small_scalar _ hM
  refine ⟨(ha ξ hξ).1,fun z hz hm => ⟨fun h => ⟨?_,?_⟩,fun h => ?_⟩⟩
  · exact calibrated_optimum p hw hp H he hM ha hz h hm
  · exact calibrated_optimum p₁ hw₁ hp₁ H₁ he₁ hM ha hz h hm
  · exact calibrated_join p₁ hw₁ hp₁ H₁ he₁ hM ha hz h hm

end BoundaryDomains.Phase
