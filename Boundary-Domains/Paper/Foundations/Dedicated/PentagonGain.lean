import Theoretical.Foundations.Dedicated.UniformSlots
import Theoretical.Foundations.Dedicated.FiveLines
import Paper.Foundations.Packing.OddCycle
import Paper.Foundations.Costs.FinitePrice

/-! # The two-dimensional value is a lower bound against all three hard substitutions -/

noncomputable section
namespace BoundaryDomains.Dedicated

open Matrix Real BoundaryDomains.Cycle
open scoped Matrix Classical

theorem winning_pentagon {N : ℕ} (hn : 5 ≤ N) :
    (∀ v, IsProjection (plane 2 v) ∧ IsProjection (1-plane 2 v) ∧
      IsProjection (plane 2 v)ᵀ ∧ IsProjection (1-(plane 2 v)ᵀ)) ∧
    success (edges 2) (plane 2) (N-5) =
      1-1/(N:ℝ) + (5*(1+Real.sqrt 5)/8)/(N:ℝ)^2 ∧
    1-1/(N:ℝ) + strict .complex (edges 2)/(N:ℝ)^2 <
      success (edges 2) (plane 2) (N-5) ∧
    strict .complex (edges 2) < 5*(1+Real.sqrt 5)/8 ∧
    5*(1+Real.sqrt 5)/8 ≤ beta (edges 2) 2 := by
  have hc : Fintype.card (Vertex 2) = 5 := by simp [Vertex]
  have he := uniform_success (N-5) (by rw [hc]; omega) oriented (fun v => plane_proj (k:=2) v)
  have hN : (Fintype.card (Vertex 2):ℝ) + (↑(N-5:ℕ):ℝ) = N := by
    rw [hc,Nat.cast_sub hn]
    ring
  dsimp only at he
  rw [hN,plane_reward] at he
  have hx : strict .complex (edges 2) < 5*(1+Real.sqrt 5)/8 := by
    rw [(pentagon .complex).1]
    have hh : 11/5 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hp : 0 < N := by omega
  refine ⟨fun v => ?_,he,?_,hx,?_⟩
  · obtain ⟨a,b,_,_,c,d,_⟩ := pair_complete (plane_proj (k:=2) v)
    exact ⟨a,b,c,d⟩
  · rw [he]
    exact add_lt_add_right (div_lt_div_of_pos_right hx (by positivity)) _
  rw [← plane_reward]
  exact rewarded_le_beta _ (by decide) plane_proj (by norm_num)

end BoundaryDomains.Dedicated
