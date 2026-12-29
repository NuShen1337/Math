import Theoretical.Bounds.Panel.PanelAmplify
import Statement.Bounds.Panel.PanelDisplay
import Theoretical.Bounds.Diagram.StartCover

/-! # Amplification preserves the full partition and every incidence constraint -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem amplify_clique [Fintype I] {P : Table I d} (hp : Clique P)
    (hh : ∑ i, P i = 1) (k : ℕ) : Clique (fun i => amplify k (P i)) ∧ ∑ i, amplify k (P i) = 1 := by
  refine ⟨Compiler.amplified_clique hp k,?_⟩
  rw [← map_sum,hh,← Factor.repeat_eq,Factor.repeat_one]

end BoundaryDomains.Bounds.Panels
