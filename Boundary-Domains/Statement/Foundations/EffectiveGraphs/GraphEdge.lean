import Statement.Foundations.Oracle.OracleGraph

/-! # A total edge relation on external indices -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def Graph.edge (T : Graph) (i j : ℕ) : Prop :=
  ∃ hi : i < T.n, ∃ hj : j < T.n, T.G.Adj ⟨i,hi⟩ ⟨j,hj⟩

end BoundaryDomains.Effective
