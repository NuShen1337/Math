import Paper.Foundations.RealInput.RealOrder
import Theoretical.Foundations.RefineClock.ClockChange
import Paper.Foundations.Busy.BusyFinal

/-! # One decidable graph family for every universal interpreter -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open FiniteTest

theorem busy_family_interpreters (g : MIPHalting) (r : RealInput.Ordinary) :
    ∃ F : Samples, Separated F ∧
      Computes Zero (fun p : ℕ × Graph => F.member p.1 p.2) ∧
      (∀ b, SameDegree (F.D b) jump ∧ Dominates (F.D b)) ∧
      ∀ M : Interpreter, Universal M →
        ∃ ρ σ : ℕ → ℕ, GrowthScale ρ ∧ GrowthScale σ ∧
          ∃ n₀, ∀ n ≥ n₀, clockBound M (ρ n) < F.D .near n ∧
            F.D .near n ≤ F.D .hit n ∧ F.D .hit n ≤ clockBound M (σ n) := by
  obtain ⟨F,h⟩ := g.separated
  obtain ⟨hd,_,_,hb,ρ,σ,hr,hs,n₀,he⟩ := worst_dimensions h (RealInput.finite_order r)
  refine ⟨F,h,hd,hb,fun M hM => ?_⟩
  obtain ⟨u,v,hu,hv,k,hk⟩ := hM.scales hr hs
  refine ⟨u,v,hu,hv,max n₀ k,fun n hn => ?_⟩
  obtain ⟨hl,hm,hg⟩ := he n (le_of_max_le_left hn)
  obtain ⟨h₁,h₂⟩ := hk n (le_of_max_le_right hn)
  exact ⟨h₁.trans_lt hl,hm,hg.trans h₂⟩

end BoundaryDomains.Effective
