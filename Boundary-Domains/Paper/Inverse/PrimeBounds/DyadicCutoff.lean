import Theoretical.Inverse.PrimeBounds.AllOmissions
import Paper.Inverse.PrimeBounds.DyadicProduct

/-! # A dyadic choice large enough for every omission -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

theorem dyadic_room (hp : 0 < p) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ j : ℕ,
      let L : ℕ := 2^j
      cutoff t ≤ L ∧ (L:ℝ) ≤ 32*log (1/t) ∧
      log (10*Real.pi/t) ≤ (L:ℝ)/2-log (6*(p:ℝ))-2*log L ∧
      (∀ D : Finset ℕ, D.card ≤ 2 → 10*Real.pi/((↑(∏ m ∈ pool p L \ D,m):ℝ)) ≤ t) ∧
      (L.primeCounting:ℝ) ≤ 4*L/log L := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((small_log.and (common_product hp)).and count_four)
  filter_upwards [time_tends.eventually (eventually_gt_atTop 1),
    time_tends.eventually (eventually_ge_atTop (log (10*Real.pi)+log (6*(p:ℝ)))),
    cutoff_tends.eventually (eventually_ge_atTop N),self_mem_nhdsWithin] with t ht h₁ hn htp
  change 0 < t at htp
  obtain ⟨j,hj,hj',_⟩ := first_power (16*log (1/t)) (by linarith)
  let L : ℕ := 2^j
  have hL : (L:ℝ) = (2:ℝ)^j := by simp [L]
  rw [← hL] at hj hj'
  have hc : cutoff t ≤ L := Nat.ceil_le.mpr hj
  obtain ⟨⟨hs,hb⟩,hq⟩ := hN L (hn.trans hc)
  have hp' : (1:ℝ) ≤ L := by linarith
  have hv : √(L:ℝ) ≤ L := by nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) L)]
  have he : log (10*Real.pi/t) ≤ (L:ℝ)/2-log (6*(p:ℝ))-2*log L := by
    rw [show 10*Real.pi/t = 10*Real.pi*(1/t) by ring,log_mul (by positivity) (by positivity)]
    linarith
  exact ⟨j,hc,by change (L:ℝ) ≤ _; linarith,he,hb t htp he,hq⟩

end BoundaryDomains.Phase
