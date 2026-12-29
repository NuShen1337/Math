import Paper.Inverse.OrderWindow.JointTheorem
import Theoretical.Foundations.Coefficients.Realification

/-! # The common graph and constants used in the window and slack consequences -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem joint_orders (siegel : Factor.SiegelFourSquares)
    (hu : 0 ≤ u) (hu' : IsAlgebraic ℚ u) (hv : 0 ≤ v) (hv' : IsAlgebraic ℚ v)
    {a : ℚ} (ha : 0 < a) (hb : a < 1) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ) (K c C : ℝ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      strict .rational A.Adj = Q-u-v ∧ strict .complex A.Adj = Q-v ∧
      (∀ F, soft F A.Adj = Q) ∧
      (∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F A.Adj d 0 ≤ strict F A.Adj-1/d) ∧
      0 < K ∧ 0 < c ∧ 0 < C ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 → ∃ d : ℕ, Minimum .complex A.Adj 0
        (strict .complex A.Adj-t) d ∧ (d:ℝ) ≤ K/t) ∧
      ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff, envelope F A.Adj z = Q ∧
        ∃ d, Minimum F A.Adj z Q d ∧ c*z^(-(a:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(a:ℝ)) := by
  obtain ⟨Y,i,A,Q,_,_,hc,hd,hg,hq,ht,hs,hm,⟨K,hK,hk⟩,⟨c,C,hl,hu,hw⟩,_⟩ :=
    joint_realization siegel hu hu' hv hv' ha hb r
  refine ⟨Y,i,A,Q,K,c,C,hc,hd,hg,hq,ht,hs,hm,hK,hl,hu,?_,hw⟩
  intro t hp hb
  obtain ⟨d,hd,_,hu⟩ := hk .complex t hp hb
  exact ⟨d,hd,hu⟩

end BoundaryDomains.Joint
