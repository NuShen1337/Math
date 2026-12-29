import Paper.Inverse.ContestSeries.PriceSelection
import Theoretical.Inverse.ContestSeries.NegLiouville
import Paper.Inverse.CostSwitching.ComplementaryProgram

/-! # Two complementary gaps of any prescribed enumerable degree -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem complementary_gaps (siegel : Factor.SiegelFourSquares) (hm : MIPHalting)
    (he : Lists Zero E) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (M : ℕ) (u : ℝ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      (∀ d : ℕ, 0 < d → optimum .rational A.Adj d 0 = M) ∧
      strict .complex A.Adj = M+4-u ∧ soft .complex A.Adj = M+4 ∧ Price E u ∧
      Liouville (4-u) ∧ ∀ X, Reads X (4-u) ↔ Computes X E := by
  obtain ⟨J,V,fj,fv,P,u,_,_,_,_,hu,_,hP⟩ := price_selection siegel hm he
  obtain ⟨Y,fy,A,M,hc,hd,hg,hq,hr,hl⟩ :=
    Joint.complementary_program siegel P hP hu.lower hu.upper r
  exact ⟨Y,fy,A,M,u,hc,hd,hg,hq,hr,hl,hu,reflected_liouville hu.liouville,
    reflected_degree hu⟩

end BoundaryDomains.Discount
