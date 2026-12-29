import Paper.Foundations.EndpointCosts.IntervalClosed
import Paper.Foundations.GroupGraphs.FullComparison
import Paper.Foundations.Denominators.BitLength

/-! # The two half units on the very same labelled graph -/

noncomputable section
namespace BoundaryDomains.RootTable

open Program Short Compiler Filter Topology Asymptotics
open scoped Classical ENat

theorem half_intervals (p : Test 1 1 718 → Row (Register 1 718))
    (hp : ∀ i, ∀ {m : ℕ} (X : BoundaryDomains.Table (Register 1 718) m),
      (p i).value X = eval X (mainTests 1 1 i)) :
    let H := undirected _ (global_irrefl p)
    let q : ℝ := globalQuota p
    (∀ F, {t | Escapes F H.Adj t} = Set.Ioc (q-1/2) q) ∧
    ∃ d : ℕ, 0 < d ∧ optimum .complex H.Adj d 0 = q-1/2 ∧
      ∀ t : ℝ, q-1 < t → t ≤ q-1/2 →
        (∀ z : ℝ, 0 < z → Reaches .rational H.Adj z t (d+d)) ∧
        (fun z : ℝ => (GridCost.bits (GridCost.minimum H.Adj (d+d) z t):ℝ))
          =Θ[𝓝[>] 0] (fun z => Real.log (1/z)) := by
  let H := undirected _ (global_irrefl p)
  let q : ℝ := globalQuota p
  obtain ⟨_,hw,⟨hq,_⟩,_,hc,_,d,hd,hopt⟩ := three_values_on p hp
  have hreal : optimum .real H.Adj (d+d) 0 = q-1/2 :=
    (hopt (d+d) (by omega) (dvd_add (dvd_refl d) (dvd_refl d))).2
  have hr : Reaches .real H.Adj 0 (q-1/2) (d+d) :=
    (reaches_iff (by omega) le_rfl).mpr hreal.ge
  refine ⟨?_,d,hd,(hopt d hd (dvd_refl d)).1,?_⟩
  · intro F
    have hl : Reaches .real H.Adj 0 (strict .complex H.Adj) (d+d) := hc.symm ▸ hr
    have hplateau (K : Coeff) (z) (hz : 0 < z) (hu : z ≤ 1/2^27) :
        IsGreatest (spectrum K H.Adj z) (soft .complex H.Adj) :=
      (hw .complex).1.symm ▸ (hw K).2 z hz hu
    have h := Pricing.plateau_targets (by norm_num) hl hplateau F
    exact h.trans (congrArg₂ Set.Ioc hc (hw .complex).1)
  intro t h₁ h₂
  have hq' : optimum .rational H.Adj (d+d) 0 < t :=
    (optimum_le_envelope .rational H.Adj (by omega) le_rfl).trans_lt (hq.trans_lt h₁)
  exact ⟨fun z hz => (hr.rational_of_real hz).relax le_rfl h₂,
    GridCost.bit_length (by omega) hq' (h₂.trans_eq hreal.symm)⟩

end BoundaryDomains.RootTable
