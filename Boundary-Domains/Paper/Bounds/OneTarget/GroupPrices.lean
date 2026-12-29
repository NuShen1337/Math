import Paper.Bounds.OneTarget.TargetPrice
import Paper.Foundations.GroupGraphs.FullComparison
import Paper.Foundations.GroupGraphs.JoinGraph

/-! # The two finite-group examples at their common limiting thresholds -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] {G : V → V → Prop} {F : Coeff}
  {b k n t p d : ℕ} {u v x : ℝ}


theorem half_spread :
    ∃ (Y : Type) (_ : Fintype Y) (H : SimpleGraph Y) (Q : ℕ),
      Fintype.card Y = 11*Q ∧ 0 < Q ∧ (∀ F, soft F H.Adj = Q) ∧
      ∀ p : ℕ, p.Prime → ∀ F : Coeff,
        endpointBill F H.Adj Q p = {(0,endpointLoss F (1/2) (1/2))} := by
  obtain ⟨a,H,hc,ht,⟨hq,_⟩,⟨hi,_⟩,hx,hr,_⟩ := RootTable.three_values
  let Q := Compiler.globalQuota a
  have h0 : (0:ℝ) ≤ strict .rational H.Adj :=
    (score_nonneg _).trans ((fits_zero .rational H.Adj 1 le_rfl).le_envelope Nat.one_pos)
  have hk : 0 < Q := by
    have hj : (0:ℝ) < Q := by unfold Q; linarith
    exact_mod_cast hj
  have : Nonempty (Compiler.GlobalGraph a) :=
    Fintype.card_pos_iff.mp (hc.symm ▸ Nat.mul_pos (by decide : 0 < 11) hk)
  refine ⟨_,inferInstance,H,Q,hc,hk,fun F => (ht F).1,?_⟩
  intro p hp F
  rw [at_limit hk (ht .complex).1 F hp]
  suffices (Q:ℝ)-strict F H.Adj = endpointLoss F (1/2) (1/2) by rw [this]
  unfold Q
  cases F <;> simp only [endpointLoss,hq,hi,hx,hr] <;> ring

theorem unit_spread :
    ∃ (Y : Type) (_ : Fintype Y) (G : SimpleGraph Y) (B : ℕ),
      Fintype.card Y = 12*B-1 ∧ G.Connected ∧ 3 ≤ B ∧ (∀ F, soft F G.Adj = B) ∧
      ∀ p : ℕ, p.Prime → ∀ F : Coeff, endpointBill F G.Adj B p = {(0,1)} := by
  obtain ⟨a,H,h⟩ := RootTable.unit_graph
  let B := Compiler.globalQuota a
  let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
  have hk : 0 < B := lt_of_lt_of_le (by decide : 0 < 3) h.1
  have := h.2.1.nonempty
  have hs (F : Coeff) : soft F G.Adj = (B:ℝ) := (h.2.2.2 F).2.2.2
  refine ⟨_,inferInstance,G,B,h.2.2.1,h.2.1,h.1,hs,?_⟩
  intro p hp F
  have he : strict F G.Adj = (B:ℝ)-1 := (h.2.2.2 F).2.2.1
  rw [at_limit hk (hs .complex) F hp,he,sub_sub_cancel]

end BoundaryDomains.Bounds.Capacity
