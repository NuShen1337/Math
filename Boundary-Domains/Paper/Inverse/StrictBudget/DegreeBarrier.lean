import Paper.Inverse.StrictBudget.BoundComputes
import Paper.Inverse.EffectiveProgram.DegreeAlgorithm

/-! # The second enumerator obstructs every computable strict-order bound on the printed graph -/

noncomputable section
namespace BoundaryDomains.Effective

open Filter Topology FiniteTest
open scoped Classical ENat

variable {T : Graph} {X : Oracle} {B : ℕ → ℕ} {E : ℕ → Prop} {j Q : ℕ} {v : ℝ}

open Counter CodeGraph Discount Real

theorem degree_barrier (siegel : Factor.SiegelFourSquares) (hm : MIPHalting)
    (hr : RealInput.Ordinary) :
    ∃ P : Template, ∀ (e f : ℕ) (α : ℚ), 0 < α → α < 1 → ∀ r : ℕ,
      let Z := degreeGraph P e f α r
      let A := strict .complex Z.1.G.Adj
      ∃ u v : ℝ, Price (listed e) u ∧ Price (listed f) v ∧
        Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ r ≤ Z.1.G.girth ∧
        strict .rational Z.1.G.Adj = Z.2-u-v ∧ A = Z.2-v ∧
        (∀ F, soft F Z.1.G.Adj = Z.2) ∧
        (¬Computes Zero (listed f) → ∀ B : ℕ → ℕ, Run Zero B →
          ∃ᶠ j in atTop, ∃ d, B j < d ∧ Minimum .complex Z.1.G.Adj 0 (A-(1/2:ℝ)^j) d) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
          envelope F Z.1.G.Adj z = Z.2 ∧ ∃ d, Minimum F Z.1.G.Adj z Z.2 d ∧
            c*z^(-(α:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(α:ℝ)) := by
  obtain ⟨P,hP⟩ := degree_algorithm siegel hm
  refine ⟨P,fun e f α ha hb r => ?_⟩
  let D := (degreeGraph P e f α r).1
  let T : Graph := ⟨D.n,D.G⟩
  obtain ⟨u,v,hu,hv,hc,hd,hg,hq,ht,hs,_,hw⟩ := hP e f α ha hb r
  exact ⟨u,v,hu,hv,hc,hd,hg,hq,ht,hs,
    fun he _ hb => strict_orders_frequent (T:=T) hr hv ht he hb,hw⟩

end BoundaryDomains.Effective
