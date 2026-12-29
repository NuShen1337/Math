import Paper.Inverse.PhaseBudget.WindowOrders
import Paper.Foundations.GroupGraphs.WeightedGraph
import Paper.Foundations.GroupProgram.FirstPrice

/-! # Strict separation on the same labeled graph and in every physical order -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

open RootTable Matrix Forms LocalRepair RankCost Program Short Compiler

theorem first_floor_upper (p : Test 1 1 718 → Row (Register 1 718))
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 1 718) n),
      (p j).value X = eval X (mainTests 1 1 j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z)
    (d : ℕ) (hd : 0 < d) :
    optimum .complex H.Adj d 0 ≤ (globalQuota p:ℝ)-1/2 := by
  apply cap_here _ hd
  intro m hm
  rw [le_sub_comm,he,global_exact (L := p) (mainTests 1 1) (fun j => hp j) hm]
  exact first_floor .complex hm

theorem unit_floor_upper (p : Test unitCopies 2 718 → Row (Register 2 718))
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 2 718) n),
      (p j).value X = eval X (mainTests unitCopies 2 j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z)
    (d : ℕ) (hd : 0 < d) :
    optimum .complex H.Adj d 0 ≤ (globalQuota p:ℝ)-1 := by
  apply cap_here _ hd
  intro m hm
  rw [le_sub_comm,he,global_exact (L := p) unitProgram (fun j => hp j) hm,unit_price hm]

theorem strict_below_cap (hu : 0 < u)
    (hs : ∀ d, 0 < d → optimum .complex E d 0 ≤ q-u) :
    strict .complex E < q := by
  have ht : strict .complex E ≤ q-u := envelope_le le_rfl
    (fun d hd _ hp => hp.le_optimum.trans (hs d hd))
  exact ht.trans_lt (sub_lt_self _ hu)

end BoundaryDomains.Phase
