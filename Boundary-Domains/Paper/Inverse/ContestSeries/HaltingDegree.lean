import Paper.Inverse.ContestSeries.ComplementaryGaps
import Theoretical.Foundations.Oracle.FiniteSimulation

/-! # The halting degree in each of the two gaps -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem halting_degree (siegel : Factor.SiegelFourSquares) (hm : MIPHalting) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (M : ℕ) (u : ℝ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      (∀ d : ℕ, 0 < d → optimum .rational A.Adj d 0 = M) ∧
      strict .complex A.Adj = M+4-u ∧ soft .complex A.Adj = M+4 ∧
      2 ≤ u ∧ u < 3 ∧ Lists Zero (fun q : ℚ => u < (q:ℝ)) ∧
      ∀ X, (Reads X u ↔ Run X jump) ∧ (Reads X (4-u) ↔ Run X jump) := by
  obtain ⟨Y,fy,A,M,u,hc,hd,hg,hq,hr,hl,hu,_,he⟩ :=
    complementary_gaps siegel hm halting_list r
  exact ⟨Y,fy,A,M,u,hc,hd,hg,hq,hr,hl,hu.lower,hu.upper,hu.semicomputable,
    fun X => ⟨hu.degree X,he X⟩⟩

end BoundaryDomains.Discount
