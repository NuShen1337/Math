import Paper.Foundations.GroupGraphs.JoinGraph

/-! # An order-independent unit gap with the per-vertex normalization -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

theorem unit_example :
    ∃ (B : ℕ) (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      3 ≤ B ∧ G.Connected ∧ Fintype.card W = 12*B-1 ∧
      ∀ F, (∀ d, 0 < d → optimum F G.Adj d 0 = (B:ℝ)-1) ∧
        (∀ t, 0 < t → t ≤ 1/2^28 → IsGreatest (spectrum F G.Adj t) (B:ℝ)) ∧
        strict F G.Adj = (B:ℝ)-1 ∧ soft F G.Adj = (B:ℝ) ∧
        soft F G.Adj - strict F G.Adj = 1 ∧
        (soft F G.Adj - strict F G.Adj) / Fintype.card W = (1:ℝ)/(12*B-1) := by
  obtain ⟨p,H,hb,hc,hs,hr⟩ := unit_graph
  let B := globalQuota p
  let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
  refine ⟨B,_,inferInstance,G,hb,hc,hs,fun F => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hr F
  have hgap : soft F G.Adj - strict F G.Adj = 1 := by
    rw [show soft F G.Adj = (B:ℝ) from h₄,show strict F G.Adj = (B:ℝ)-1 from h₃,
      sub_sub_cancel]
  refine ⟨h₁,h₂,h₃,h₄,hgap,?_⟩
  have hn : 1 ≤ 12*B := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by decide) (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hb)))
  rw [hgap,hs,Nat.cast_sub hn,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

end BoundaryDomains.RootTable
