import Theoretical.Inverse.SeriesDegrees.DiscountWeights
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Absolute convergence under the vertex-count bound -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem weighted_pos (hs : OneSeries U.G m ρ T L) (i : ℕ) :
    0 < paymentWeight ρ T L i := by
  rw [← cast_coefficient]
  exact Rat.cast_pos.mpr (coefficient_pos hs i)

theorem summable_payments (hs : OneSeries U.G m ρ T L)
    {u : Graph → ℝ} (hu : ∀ G, 0 ≤ u G ∧ u G ≤ G.n) :
    Summable (fun i => paymentWeight ρ T L i * u (L i)) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (weighted_pos hs i).le (hu _).1)
    (fun i => ?_) h
  exact le_trans (mul_le_mul_of_nonneg_left (hu _).2 (weighted_pos hs i).le) (payment_bound hs i)

theorem size_bounds (G : Graph) : 0 ≤ graphSize G ∧ graphSize G ≤ G.n := by
  exact ⟨Nat.cast_nonneg _,le_rfl⟩

theorem unused_bounds {u : Graph → ℝ} (hu : ∀ G, 0 ≤ u G ∧ u G ≤ G.n)
    (G : Graph) : 0 ≤ unused u G ∧ unused u G ≤ G.n := by
  exact ⟨sub_nonneg.mpr (hu G).2,sub_le_self _ (hu G).1⟩

end BoundaryDomains.Effective
