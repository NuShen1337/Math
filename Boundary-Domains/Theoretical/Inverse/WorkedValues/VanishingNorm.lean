import Theoretical.Foundations.Costs.OptimalCut

/-! # Full exact rank along a norm-null sequence -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

theorem full_rank_limit (d : ℕ) :
    ∃ A : ℕ → Square d, Tendsto (fun i => ‖A i‖) atTop (𝓝 0) ∧
      ∀ i, badCount (A i) 0 = d := by
  refine ⟨fun i => (1/((i:ℂ)+1)) • (1:Square d),?_,fun i => ?_⟩
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ)).smul_const (1:Square d)
    simpa using ht.norm
  have hp : (i:ℂ)+1 ≠ 0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
  have hh : (1:ℂ)/((i:ℂ)+1) ≠ 0 := one_div_ne_zero hp
  rw [badCount_at_zero,rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hh),rank_one,Fintype.card_fin]

end BoundaryDomains.Short
