import Theoretical.Foundations.Dedicated.CycleCharge
import Paper.Foundations.Packing.OddCycle
import Paper.Foundations.Costs.FinitePrice

/-! # The odd-cycle price interval includes its left endpoint -/

noncomputable section
namespace BoundaryDomains.Dedicated

open Matrix Finset Filter BoundaryDomains.Cycle
open scoped Matrix Classical Topology

theorem price_shift (k : ℕ) {x y : ℝ} (hy : 0 ≤ y) :
    beta (edges k) x - beta (edges k) y ≤ (2*k+1:ℝ)*|y-x| := by
  apply sub_le_iff_le_add.mpr
  refine csSup_le (rewardedScores_nonempty _ _) ?_
  rintro _ ⟨d,hd,P,hp,rfl⟩
  have h := rewarded_le_beta (edges k) hd hp hy
  obtain ⟨hn,hm⟩ := cycle_charge hd hp
  have hx := mul_le_mul_of_nonneg_right (le_abs_self (y-x)) hn
  have hu := mul_le_mul_of_nonneg_left hm (abs_nonneg (y-x))
  linarith

theorem cycle_price_lipschitz (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |beta (edges k) x - beta (edges k) y| ≤ (2*k+1:ℝ)*|x-y| := by
  have he := price_shift (x:=x) k hy
  rw [abs_sub_comm y x] at he
  exact abs_le.mpr ⟨by linarith [price_shift (x:=y) k hx],he⟩

theorem cycle_price (k : ℕ) {l : ℝ} (hl : 1/(jump k)^2 ≤ l) :
    beta (edges k) l = k := by
  have hj := jump_positive k
  have hp : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hm : 1 ≤ l * jump k ^ 2 := (div_le_iff₀ (by positivity)).mp hl
  have hlim : Tendsto (fun t : ℝ => (2*k+1:ℝ)*t+k) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h.const_mul (2*k+1:ℝ)).add_const (k:ℝ)
  refine le_antisymm ?_ (((endpoints .complex k).2.symm.le).trans (soft_le_beta _ hp.le))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have ha : Real.sqrt (1/(l+t)) < jump k := by
    apply (Real.sqrt_lt (by positivity) hj.le).mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [show 0 < t * jump k ^ 2 by positivity]
  have he : beta (edges k) (l+t) ≤ k := by
    refine (price_bounds _ (by positivity : 0 < l+t)).2.trans ?_
    refine envelope_le (Real.sqrt_nonneg _) fun d hd P h => h.le_optimum.trans ?_
    exact (plateau _ k d hd (Real.sqrt_nonneg _) ha).le
  have hs := price_shift (x:=l) k (by positivity : 0 ≤ l+t)
  rw [add_sub_cancel_left,abs_of_pos ht'] at hs
  linarith

end BoundaryDomains.Dedicated
