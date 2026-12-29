import Statement.Foundations.Oracle.OracleGraph
import Statement.Foundations.Saturation.ArenaGraph

/-! # Languages of endpoint comparisons -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

abbrev Threshold := Graph × ℚ

def High (p : Threshold) : Prop := (p.2:ℝ) ≤ p.1.a

def Low (p : Threshold) : Prop := p.1.a ≤ (p.2:ℝ)

def Perfect (p : Threshold) : Prop := p.1.a = (p.2:ℝ)

def StrictEqual (p : Threshold) : Prop := p.1.A = (p.2:ℝ)

def Equality (T : Graph) : Prop := T.v = 0

def PositiveGap (T : Graph) : Prop := 0 < T.v

def Saturates (p : Graph × ℕ) : Prop :=
  Saturation.HasPartition p.1.G p.2 ∧ p.1.a = (p.2:ℝ)

def StrictHigh (p : Threshold) : Prop := (p.2:ℝ) ≤ p.1.A

def GapHigh (p : Threshold) : Prop := (p.2:ℝ) ≤ p.1.v

def GapAt (δ : ℚ) (T : Graph) : Prop := (δ:ℝ) ≤ T.v

end BoundaryDomains.Effective
