import Paper.Inverse.ContestSeries.PriceSelection
import Paper.Inverse.CostSwitching.IndependentPrograms

/-! # Independently prescribed degrees and a prescribed dimension exponent -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

open Real Filter Topology

theorem independent_degrees (siegel : Factor.SiegelFourSquares) (hm : MIPHalting)
    (he : Lists Zero E) (hb : Lists Zero B) {α : ℚ} (ha : 0 < α) (ha' : α < 1) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ) (u v : ℝ),
      Price E u ∧ Price B v ∧ A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      strict .rational A.Adj = Q-u-v ∧ strict .complex A.Adj = Q-v ∧
      (∀ F, soft F A.Adj = Q) ∧
      (∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F A.Adj d 0 ≤ strict F A.Adj-1/d) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
        envelope F A.Adj z = Q ∧ ∃ d, Minimum F A.Adj z Q d ∧
          c*z^(-(α:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(α:ℝ)) := by
  obtain ⟨J,V,fj,fv,P,u,_,_,_,_,hu,_,hP⟩ := price_selection siegel hm he
  obtain ⟨I,Z,fi,fz,R,v,_,_,_,_,hv,_,hR⟩ := price_selection siegel hm hb
  obtain ⟨Y,fy,A,Q,hA⟩ := Joint.independent_programs siegel P R hP hR ha ha' r
  exact ⟨Y,fy,A,Q,u,v,hu,hv,hA⟩

end BoundaryDomains.Discount
