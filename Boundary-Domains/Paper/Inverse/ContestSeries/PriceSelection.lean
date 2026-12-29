import Paper.Inverse.ContestSeries.PaidList

/-! # The same strict cost over all coefficient fields -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

open Program

theorem price_selection (siegel : Factor.SiegelFourSquares) (hm : MIPHalting)
    (he : Lists Zero E) :
    ∃ (J A : Type) (_ : Fintype J) (_ : Fintype A) (P : J → Expr A)
      (u : ℝ) (W : Weights) (ρ : ℚ), 0 < ρ ∧ ρ < 1 ∧ Price E u ∧
      u=quoted W (interlace E) ρ ∧ ∀ F, best F P 0=u := by
  obtain ⟨p,W,ρ,u,hp,hq,hi,hw,hb⟩ := paid_list siegel hm he
  let P := Controller.device (Counter.engine p) (Controller.emit false (Counter.tag p))
  exact ⟨_,_,inferInstance,inferInstance,P,u,W,ρ,hp,hq,hi,hw,hb⟩

end BoundaryDomains.Discount
