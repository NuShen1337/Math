import Paper.Inverse.PhaseRates.PeriodRate
import Paper.Inverse.Switches.LimitSwitch

/-! # The unit program and its limiting switch with the same dimension estimate -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k d : ℕ} {u t : ℝ}

open Program

theorem unit_program :
    (∀ d, 0 < d → ∀ X : BoundaryDomains.Table (Register 2 718) d,
      Feasible .complex X → d ≤ ∑ j, (eval X (unitProgram j)).rank) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate t ∧
        ∃ X : BoundaryDomains.Table (Register 2 718) d, Feasible .complex X ∧
          ∀ j, ‖eval X (unitProgram j)‖ ≤ t := by
  refine ⟨fun d hd X hx => ?_,unit_rate⟩
  simpa only [numerator,badCount_at_zero] using unit_lower hx hd

variable {V J : Type} [Fintype J] {x : ℝ}

theorem limiting_switch (L : J → Expr V) (hr : best .rational L 0 = x)
    (hc : best .complex L 0 = x) :
    best .rational (limitGate L unitProgram) 0 = x ∧
    best .complex (limitGate L unitProgram) 0 = x ∧
    limiting .complex (limitGate L unitProgram) = 0 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ d : ℕ,
      0 < d ∧ log (d:ℝ) ≤ C * rate t ∧ price .complex (limitGate L unitProgram) d t = 0 ∧
      ∃ X : BoundaryDomains.Table (Switched V (Register 2 718)) d, Feasible .complex X ∧
        ∀ j, ‖eval X (limitGate L unitProgram j)‖ ≤ t := by
  obtain ⟨h₁,h₂,h₃⟩ := limit_switch_values L hr hc
  obtain ⟨C,hC,hu⟩ := unit_rate
  refine ⟨h₁,h₂,h₃,C,hC,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with t hh ht
  obtain ⟨d,hd,hl,X,hX,h⟩ := hh
  obtain ⟨Y,hY,hy⟩ := limited_on L (show 0 < t from ht).le hX h
  exact ⟨d,hd,hl,price_of_residuals hY hy,Y,hY,hy⟩

end BoundaryDomains.Phase
