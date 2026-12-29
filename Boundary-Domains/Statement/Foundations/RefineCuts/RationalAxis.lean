import Statement.Foundations.Oracle.OracleGraph

/-! # The arithmetic gap of a numbered graph -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def Graph.u (T : Graph) : ℝ := T.A - strict .rational T.G.Adj

end BoundaryDomains.Effective
