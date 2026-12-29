import Theoretical.Foundations.Quantifiers.UniformWindows
import Paper.Foundations.Resources.Experiment
import Paper.Foundations.Packing.JoinUnit

/-! # The two open intervals with uniform budgets and windows -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat

variable {V : Type*} [Fintype V] {E : V → V → Prop}
variable {τ z w : ℝ} {F H : Coeff} {b d : ℕ}

theorem uniform_below_middle (h : τ < strict .complex E) :
    ∃ b : ℕ, 0 < b ∧ ∀ F : Coeff, ∀ z : ℝ, 0 < z → cost F E z τ ≤ b := by
  obtain ⟨b,hb⟩ := bounded_below_middle h
  obtain ⟨d,hd,hr⟩ := cost_le_iff.mp (hb 1 zero_lt_one)
  refine ⟨b,hr.1.trans_le hd,fun F z hz => ?_⟩
  exact (cost_le_of_transfer (fun _ hq => Reaches.enlarge_rational hq F)).trans (hb z hz)

theorem two_intervals (E : V → V → Prop) (τ : ℝ) :
    (τ < strict .complex E →
      (∃ b : ℕ, 0 < b ∧ ∀ F : Coeff, ∀ z : ℝ, 0 < z → cost F E z τ ≤ b) ∧
      (strict .rational E < τ → cost .rational E 0 τ = ⊤)) ∧
    (strict .complex E < τ → τ < soft .complex E →
      (∀ F : Coeff, ∀ z : ℝ, 0 < z → cost F E z τ < ⊤) ∧
      (∀ F : Coeff, Tendsto (fun z : ℝ => cost F E z τ) (𝓝[>] 0) (𝓝 ⊤)) ∧
      (∀ b : ℕ, ∃ z : ℝ, 0 < z ∧ ∀ F : Coeff, ∀ w : ℝ, 0 < w → w ≤ z →
        (b : ℕ∞) < cost F E w τ)) ∧
    (soft .complex E < τ →
      ∃ z : ℝ, 0 < z ∧ ∀ F : Coeff, ∀ w : ℝ, 0 < w → w ≤ z → cost F E w τ = ⊤) := by
  refine ⟨fun h => ⟨uniform_below_middle h,fun hr => (arithmetic_interval hr h).1⟩,?_,?_⟩
  · intro ha hs
    refine ⟨fun F _ hz => finite_below_soft hs F hz,cost_tendsto_top ha,fun b => ?_⟩
    obtain ⟨z,hz,he⟩ := uniform_escape ha b
    exact ⟨z,hz,fun F w _ hw => he F w hw⟩
  · intro hs
    obtain ⟨z,hz,he⟩ := uniform_above_soft hs
    exact ⟨z,hz,fun F w _ hw => he F w hw⟩

end BoundaryDomains
