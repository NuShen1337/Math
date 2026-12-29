import Paper.Inverse.PhaseBudget.MainBudgets

/-! # A common inverse scale for all three graphs in the phase construction -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

open RootTable Matrix Forms LocalRepair RankCost Program Short Compiler

theorem three_phase_budgets (p : Test 1 1 718 → Row (Register 1 718))
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 1 718) n),
      (p j).value X = eval X (mainTests 1 1 j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z)
    (p₁ : Test unitCopies 2 718 → Row (Register 2 718))
    (hp₁ : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 2 718) n),
      (p₁ j).value X = eval X (mainTests unitCopies 2 j)) (H₁ : SimpleGraph (GlobalGraph p₁))
    (he₁ : ∀ F d z, optimum F H₁.Adj d z = optimum F (globalEdge p₁) d z) :
    let Q := globalQuota p
    let B := globalQuota p₁
    let G := graphJoin H₁ (⊥ : SimpleGraph (Fin (B-1)))
    FirstOrders H.Adj Q (1/2^27) ∧
    FirstOrders H₁.Adj B (1/2^27) ∧
    FirstOrders G.Adj B (1/2^28) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ r, 0 < r → r ≤ c →
      Tendsto (budgetWindow r) atTop (𝓝[>] 0) ∧
      ((fun D : ℕ => rate (budgetWindow r D)) ~[atTop]
        (fun D => 3*r^3 * log (D:ℝ))) ∧
      FullInterval H.Adj Q (1/2^27) r ∧
      FullInterval H₁.Adj B (1/2^27) r ∧
      FullInterval G.Adj B (1/2^28) r := by
  obtain ⟨h₀,c₀,hc₀,ht₀⟩ := first_phase_budget p hp H he
  obtain ⟨h₁,c₁,hc₁,ht₁⟩ := unit_phase_budget p₁ hp₁ H₁ he₁
  obtain ⟨h₂,c₂,hc₂,ht₂⟩ := join_phase_budget p₁ hp₁ H₁ he₁
  refine ⟨h₀,h₁,h₂,min c₀ (min c₁ c₂),lt_min hc₀ (lt_min hc₁ hc₂),?_⟩
  intro r hr hs
  obtain ⟨hu,hv⟩ := le_min_iff.mp hs
  obtain ⟨hw,hx⟩ := le_min_iff.mp hv
  exact ⟨budget_tends hr,rate_equivalent hr,ht₀ r hr hu,ht₁ r hr hw,ht₂ r hr hx⟩

theorem phase_budget_examples :
    ∃ p : Test 1 1 718 → Row (Register 1 718), ∃ H : SimpleGraph (GlobalGraph p),
    ∃ p₁ : Test unitCopies 2 718 → Row (Register 2 718), ∃ H₁ : SimpleGraph (GlobalGraph p₁),
    (∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 1 718) n),
      (p j).value X = eval X (mainTests 1 1 j)) ∧
    (∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z) ∧
    (∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 2 718) n),
      (p₁ j).value X = eval X (mainTests unitCopies 2 j)) ∧
    (∀ F d z, optimum F H₁.Adj d z = optimum F (globalEdge p₁) d z) ∧
    let Q := globalQuota p
    let B := globalQuota p₁
    let G := graphJoin H₁ (⊥ : SimpleGraph (Fin (B-1)))
    FirstOrders H.Adj Q (1/2^27) ∧
    FirstOrders H₁.Adj B (1/2^27) ∧
    FirstOrders G.Adj B (1/2^28) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ r, 0 < r → r ≤ c →
      Tendsto (budgetWindow r) atTop (𝓝[>] 0) ∧
      ((fun D : ℕ => rate (budgetWindow r D)) ~[atTop]
        (fun D => 3*r^3 * log (D:ℝ))) ∧
      FullInterval H.Adj Q (1/2^27) r ∧
      FullInterval H₁.Adj B (1/2^27) r ∧
      FullInterval G.Adj B (1/2^28) r := by
  obtain ⟨p,hp⟩ := main_rows 1 1
  obtain ⟨p₁,hp₁⟩ := main_rows unitCopies 2
  obtain ⟨H,he⟩ := global_simple p
  obtain ⟨H₁,he₁⟩ := global_simple p₁
  exact ⟨p,H,p₁,H₁,hp,he,hp₁,he₁,three_phase_budgets p hp H he p₁ hp₁ H₁ he₁⟩

end BoundaryDomains.Phase
