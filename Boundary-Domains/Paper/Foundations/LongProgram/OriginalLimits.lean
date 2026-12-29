import Paper.Foundations.LongProgram.OriginalPrices
import Theoretical.Inverse.Programs.FixedProgram
import Theoretical.Foundations.Costs.Spectral

/-! # The two orders of the dimension and tolerance limits for the original lists -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair RankCost Matrix Program Short Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem original_best_zero (a b : ℕ) (ht : 0 < t) :
    best .complex (originalTests a b) t = 0 := by
  obtain ⟨d,hd,X,hx,h⟩ := original_small ht
  have hh : numerator (originalTests a b) t X = 0 :=
    Finset.sum_eq_zero fun j _ => badCount_zero (h a b j).le
  refine le_antisymm ((best_le _ _ _ hd).trans ((price_le _ _ hx).trans ?_)) (best_nonneg _ _ _)
  rw [hh,Nat.cast_zero,zero_div]

theorem original_limits (a b : ℕ) :
    Tendsto (best .complex (originalTests a b)) (𝓝[>] 0) (𝓝 0) ∧
    sInf {x | ∃ d, 0 < d ∧ limUnder (𝓝[>] 0) (price .complex (originalTests a b) d) = x} =
      best .complex (mainTests a b) 0 := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (original_best_zero a b ht).symm
  unfold best
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,(fixed_limit _ _).limUnder_eq,original_prices]

theorem both_original_limits :
    (Tendsto (best .complex (originalTests 1 1)) (𝓝[>] 0) (𝓝 0) ∧
      sInf {x | ∃ d, 0 < d ∧ limUnder (𝓝[>] 0) (price .complex (originalTests 1 1) d) = x} =
        1/2) ∧
    (Tendsto (best .complex (originalTests unitCopies 2)) (𝓝[>] 0) (𝓝 0) ∧
      sInf {x | ∃ d, 0 < d ∧
        limUnder (𝓝[>] 0) (price .complex (originalTests unitCopies 2) d) = x} = 1) ∧
    ∀ d, 0 < d → price .complex (originalTests unitCopies 2) d 0 = 1 := by
  have h : best .complex unitProgram 0 = 1 := by
    refine le_antisymm ((best_le _ _ _ one_pos).trans (unit_price one_pos).le)
      (le_best fun _ hd => (unit_price hd).ge)
  obtain ⟨h₁,h₂⟩ := original_limits 1 1
  obtain ⟨h₃,h₄⟩ := original_limits unitCopies 2
  exact ⟨⟨h₁,h₂.trans first_best⟩,⟨h₃,h₄.trans h⟩,
    fun d hd => (original_prices _ _ _ d).trans (unit_price hd)⟩

end BoundaryDomains.RootTable
