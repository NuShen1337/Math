import Paper.Foundations.GroupGraphs.HalfGraph
import Paper.Foundations.GroupGraphs.RationalOrders

/-! # Volume I, Theorem 24.4 on a single finite simple graph -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

theorem three_values_on (p : Test 1 1 718 → Row (Register 1 718))
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 1 718) n),
      (p j).value X = eval X (mainTests 1 1 j)) :
    let H := undirected _ (global_irrefl p)
    Fintype.card (GlobalGraph p) = 11*globalQuota p ∧
      (∀ F, soft F H.Adj = globalQuota p ∧
        ∀ t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum F H.Adj t) (globalQuota p:ℝ)) ∧
      (strict .rational H.Adj = (globalQuota p:ℝ)-1 ∧
        ∀ d, 0 < d → (optimum .rational H.Adj d 0 = (globalQuota p:ℝ)-1 ↔ 44 ∣ d)) ∧
      (strict .gaussian H.Adj = (globalQuota p:ℝ)-1 ∧
        ∀ d, 0 < d → (optimum .gaussian H.Adj d 0 = (globalQuota p:ℝ)-1 ↔ 22 ∣ d)) ∧
      strict .complex H.Adj = (globalQuota p:ℝ)-1/2 ∧
      strict .real H.Adj = (globalQuota p:ℝ)-1/2 ∧
      ∃ n, 0 < n ∧ ∀ d, 0 < d → n ∣ d →
        optimum .complex H.Adj d 0 = (globalQuota p:ℝ)-1/2 ∧
        optimum .real H.Adj d 0 = (globalQuota p:ℝ)-1/2 := by
  let H := undirected _ (global_irrefl p)
  have he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z :=
    fun F d z => undirected_optimum F _ _ d z
  have hw := main_windows 1 1 p hp H he
  obtain ⟨hq,hg⟩ := rational_orders 1 1 p hp H (fun F d => he F d 0)
  have hl (m : ℕ) (hm : 0 < m) : (globalQuota p:ℝ) - optimum .complex H.Adj (11*m) 0 =
      price .complex firstProgram m 0 := by
    rw [he]
    exact global_exact (mainTests 1 1) (fun j => hp j) hm
  refine ⟨global_size p,fun F => ⟨soft_value (hw F),hw F⟩,hq,hg,common_orders ?_ ?_⟩
  · intro d hd
    rw [le_sub_comm,hl d hd]
    exact first_floor .complex hd
  · obtain ⟨d,hd,hh⟩ := first_price
    exact ⟨d,hd,by rw [← (hl d hd).trans hh,sub_sub_cancel]⟩

theorem three_values :
    ∃ p : Test 1 1 718 → Row (Register 1 718), ∃ H : SimpleGraph (GlobalGraph p),
      Fintype.card (GlobalGraph p) = 11*globalQuota p ∧
      (∀ F, soft F H.Adj = globalQuota p ∧
        ∀ t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum F H.Adj t) (globalQuota p:ℝ)) ∧
      (strict .rational H.Adj = (globalQuota p:ℝ)-1 ∧
        ∀ d, 0 < d → (optimum .rational H.Adj d 0 = (globalQuota p:ℝ)-1 ↔ 44 ∣ d)) ∧
      (strict .gaussian H.Adj = (globalQuota p:ℝ)-1 ∧
        ∀ d, 0 < d → (optimum .gaussian H.Adj d 0 = (globalQuota p:ℝ)-1 ↔ 22 ∣ d)) ∧
      strict .complex H.Adj = (globalQuota p:ℝ)-1/2 ∧
      strict .real H.Adj = (globalQuota p:ℝ)-1/2 ∧
      ∃ n, 0 < n ∧ ∀ d, 0 < d → n ∣ d →
        optimum .complex H.Adj d 0 = (globalQuota p:ℝ)-1/2 ∧
        optimum .real H.Adj d 0 = (globalQuota p:ℝ)-1/2 := by
  obtain ⟨p,hp⟩ := main_rows 1 1
  exact ⟨p,undirected _ (global_irrefl p),three_values_on p hp⟩

end BoundaryDomains.RootTable
