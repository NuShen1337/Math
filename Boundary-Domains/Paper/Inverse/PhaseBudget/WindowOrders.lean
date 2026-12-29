import Paper.Inverse.PhaseBudget.MainProgramme
import Paper.Inverse.SharedScore.GlobalPrice
import Paper.Foundations.GroupGraphs.RationalOrders

/-! # A full score in physical order eleven times the assignment order -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

open RootTable Matrix Forms LocalRepair RankCost Program Short Compiler

theorem physical_witness (p : Test a b 718 → Row (Register b 718))
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register b 718) n),
      (p j).value X = eval X (mainTests a b j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z)
    (h : ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate z ∧
        ∃ X : BoundaryDomains.Table (Register b 718) d, Feasible .complex X ∧
          ∀ j, ‖eval X (mainTests a b j)‖ ≤ z) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate z ∧
      Reaches .complex H.Adj z (globalQuota p) (11*d) := by
  filter_upwards [h,self_mem_nhdsWithin] with z hz ht
  change 0 < z at ht
  obtain ⟨d,hd,hl,X,hx,hn⟩ := hz
  obtain ⟨T,hw,hs⟩ := global_threshold p hx hd ht.le
    (fun j => (hp j X).symm ▸ hn j)
  refine ⟨d,hd,hl,(reaches_iff (by positivity) ht.le).mpr ?_⟩
  rw [he]
  exact hs.ge.trans hw.le_optimum

theorem join_witness {H : SimpleGraph V} (K : SimpleGraph W)
    (h : ∀ᶠ z : ℝ in 𝓝[>] 0, ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate z ∧
      Reaches .complex H.Adj z q (11*d)) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate z ∧
      Reaches .complex (graphJoin H K).Adj z q (11*d) := by
  filter_upwards [h,self_mem_nhdsWithin] with z hz ht
  change 0 < z at ht
  obtain ⟨d,hd,hl,hn,P,hp,hs⟩ := hz
  exact ⟨d,hd,hl,hn,_,join_zero_right K hp ht.le,hs.trans_eq (padded_left P).symm⟩

end BoundaryDomains.Phase
