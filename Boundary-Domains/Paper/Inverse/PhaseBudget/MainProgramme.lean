import Paper.Inverse.PhaseRates.PeriodRate

/-! # A common residual bound for any multiplicities of the short tests -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

open RootTable Matrix Forms LocalRepair RankCost Program Short

theorem main_programme_rate (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate z ∧
        ∃ X : BoundaryDomains.Table (Register b 718) d, Feasible .complex X ∧
          ∀ j, ‖eval X (mainTests a b j)‖ ≤ z := by
  obtain ⟨C,hC,hs⟩ := period_rate
  refine ⟨C,hC,?_⟩
  filter_upwards [hs] with z h
  obtain ⟨d,hd,hl,T,U,V,Z,ht,hT,hU,hV,h₀,hu,hz,he,hq⟩ := h
  let X := assignment b 718 (mainWord Order) T U V Z
  let i : Test a b 718 := .inr (.inr (.inr ()))
  have hi : eval X (mainTests a b i) = quartic Z := assigned_five
  have hr : numerator (mainTests a b) 0 X = (eval X (mainTests a b i)).rank := by
    rw [hi]
    have hw := assigned_price a b (show (mainWord Order).length = 718+2 from main_length _)
      ht hT hU hV hu Z
    rw [expense,h₀,mul_zero,zero_add,wordError,tail_zero,← he,sub_self,rank_zero,
      mul_zero,zero_add] at hw
    exact hw
  refine ⟨d,hd,hl,X,assignment_feasible b 718 _ hu hz,fun j => ?_⟩
  by_cases hj : j = i
  · rwa [hj,hi]
  rw [outside_last _ _ _ hr j hj,norm_zero]
  exact (norm_nonneg _).trans hq

end BoundaryDomains.Phase
