import Paper.Inverse.Neutral.FiniteClock
import Theoretical.Inverse.RationalPath.UpperRate
import Theoretical.Inverse.Switchboard.ExceptionalRank
import Theoretical.Inverse.RationalPath.SelectPath

/-! # The least order of a zero-cost clock -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

open Real

theorem clock_upper (hq : 0 < q) (hp : q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ N : ℕ,
      log ((8*2^N : ℕ):ℝ) ≤ C*t^(-exponent p q) ∧
      ∀ F : Coeff, price F (neutral p q) (8*2^N) t = 0 := by
  obtain ⟨a⟩ := trajectory hq hp.le
  obtain ⟨C,hC,h⟩ := upper_rate a hq hp
  refine ⟨C,hC,fun t ht ht' => ?_⟩
  obtain ⟨N,hn,hc⟩ := h t ht ht'
  refine ⟨N,hc,fun F => le_antisymm ?_ (price_nonneg _ _ _ _)⟩
  exact (price_antitone _ _ _ (a.decrease hq hp.le N).1.le hn).trans
    (a.cost hq hp.le F N).2.le

theorem least_order (hq : 0 < q) (hp : q < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ F : Coeff, ∃ d : ℕ,
      IsLeast {m : ℕ | 0 < m ∧ price F (neutral p q) m t = 0} d ∧
      c*t^(-exponent p q) ≤ log d ∧ log d ≤ C*t^(-exponent p q) := by
  obtain ⟨c,hc,h⟩ := clock_lower hq hp
  obtain ⟨C,hC,h'⟩ := clock_upper hq hp
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,h,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with t ht hl ht'
  intro F
  obtain ⟨N,hN,hpN⟩ := h' t ht (le_of_lt ht')
  let S := {m : ℕ | 0 < m ∧ price F (neutral p q) m t = 0}
  have hn : 8*2^N ∈ S := ⟨by positivity,hpN F⟩
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨_,hn⟩
  refine ⟨sInf S,⟨hm,fun _ hk => Nat.sInf_le hk⟩,hl F _ hm.1 hm.2,?_⟩
  exact (log_le_log (by exact_mod_cast hm.1)
    (by exact_mod_cast Nat.sInf_le hn : ((sInf S:ℕ):ℝ) ≤ ((8*2^N:ℕ):ℝ))).trans hN

theorem neutral_endpoints (F : Coeff) (hq : 0 < q) (hp : q ≤ p) :
    best F (neutral p q) 0 = 0 ∧ limiting F (neutral p q) = 0 := by
  obtain ⟨a⟩ := trajectory hq hp
  have he : best F (neutral p q) 0 ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
    exact Eventually.of_forall fun N => (best_le F _ 0 (by positivity : 0 < 8*2^N)).trans
      (a.cost hq hp F N).1
  exact ⟨le_antisymm he (best_nonneg _ _ _),le_antisymm
    (limiting_le fun _ ht => (best_antitone F _ le_rfl ht.le).trans he)
    ((best_nonneg _ _ _).trans (best_le_limiting F _ zero_lt_one))⟩

end BoundaryDomains.Clock
