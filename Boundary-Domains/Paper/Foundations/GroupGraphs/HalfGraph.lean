import Paper.Foundations.GroupProgram.FirstPrice
import Paper.Foundations.GroupGraphs.WeightedGraph

/-! # The real and complex strict optima and their common attaining orders -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

theorem common_orders {W : Type} [Fintype W] {H : SimpleGraph W} {q : ℝ}
    (hc : ∀ d, 0 < d → optimum .complex H.Adj (11*d) 0 ≤ q)
    (he : ∃ d, 0 < d ∧ optimum .complex H.Adj (11*d) 0 = q) :
    strict .complex H.Adj = q ∧ strict .real H.Adj = q ∧
    ∃ n, 0 < n ∧ ∀ d, 0 < d → n ∣ d →
      optimum .complex H.Adj d 0 = q ∧ optimum .real H.Adj d 0 = q := by
  obtain ⟨d,hd,he⟩ := he
  have h : strict .complex H.Adj = q := le_antisymm
    (envelope_le le_rfl fun _ hm _ hp => hp.le_optimum.trans (cap_here hc hm))
    (he.ge.trans (optimum_le_envelope _ _ (by positivity) le_rfl))
  have ha : Reaches .complex H.Adj 0 q (11*d) :=
    (reaches_iff (by positivity) le_rfl).mpr he.ge
  have hr : strict .real H.Adj = q := le_antisymm ((strict_le_complex _ _).trans_eq h)
    (((reaches_iff (by positivity) le_rfl).mp ha.realify).trans
      (optimum_le_envelope _ _ (by positivity) le_rfl))
  refine ⟨h,hr,11*d+11*d,by positivity,fun m hm hm' => ?_⟩
  refine ⟨(cap_here hc hm).antisymm ((reaches_iff hm le_rfl).mp
    (ha.multiple hm (dvd_trans (dvd_add (dvd_refl _) (dvd_refl _)) hm'))),?_⟩
  exact ((optimum_le_envelope .real H.Adj hm le_rfl).trans_eq hr).antisymm
    ((reaches_iff hm le_rfl).mp (ha.realify.multiple hm hm'))

theorem half_graph :
    ∃ p : Test 1 1 718 → Row (Register 1 718), ∃ H : SimpleGraph (GlobalGraph p),
      Fintype.card (GlobalGraph p) = 11*globalQuota p ∧
      (∀ F, soft F H.Adj = globalQuota p ∧
        ∀ t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum F H.Adj t) (globalQuota p:ℝ)) ∧
      strict .complex H.Adj = (globalQuota p:ℝ)-1/2 ∧
      strict .real H.Adj = (globalQuota p:ℝ)-1/2 ∧
      ∃ n, 0 < n ∧ ∀ d, 0 < d → n ∣ d →
        optimum .complex H.Adj d 0 = (globalQuota p:ℝ)-1/2 ∧
        optimum .real H.Adj d 0 = (globalQuota p:ℝ)-1/2 := by
  obtain ⟨p,H,hs,hp,hw⟩ := main_graph 1 1
  refine ⟨p,H,hs,fun F => ⟨soft_value (hw F),hw F⟩,common_orders ?_ ?_⟩
  · intro d hd
    rw [le_sub_comm,hp d hd]
    exact first_floor .complex hd
  · obtain ⟨d,hd,he⟩ := first_price
    exact ⟨d,hd,by rw [← (hp d hd).trans he,sub_sub_cancel]⟩

end BoundaryDomains.RootTable
