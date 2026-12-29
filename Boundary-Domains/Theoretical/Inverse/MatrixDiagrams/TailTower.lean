import Theoretical.Inverse.Transfer.EvaluateRank

/-! # An ultrafilter containing the tails of every finite set of tests -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem tail_control (j : J) (w : Ultrafilter (Finset J × ℕ))
    (hw : (w:Filter (Finset J × ℕ)) ≤ atTop) (r : Finset J × ℕ → ℝ)
    (h₀ : ∀ p, 0 ≤ r p) (hu : ∀ p, j ∈ p.1 → r p < 1 / ((p.2:ℝ)+1)) :
    Tendsto r (w:Filter (Finset J × ℕ)) (𝓝 0) := by
  have hf : Tendsto (fun p : Finset J × ℕ => p.2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop ((∅ : Finset J),b)] with p hp
    exact hp.2
  apply Tendsto.mono_left _ hw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hf) (Eventually.of_forall h₀)
  filter_upwards [eventually_ge_atTop (({j}:Finset J),0)] with p hp
  exact (hu p (hp.1 (mem_singleton_self _))).le

end BoundaryDomains.RankRing
