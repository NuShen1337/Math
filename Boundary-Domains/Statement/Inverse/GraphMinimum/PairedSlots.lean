import Statement.Inverse.GraphMinimum.FiberRelation
import Statement.Inverse.Programs.ReturnData
import Statement.Foundations.Experiments.ResidualData

/-! # A pair of slot tables related by independent unitary conjugations -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

def direct (T : Table (I × Bool) d) : Table I d := fun v => T (v,false)

def reflected (T : Table (I × Bool) d) : Table I d :=
  fun v => T (v,true)*T (v,false)*(T (v,true))ᴴ

def edgeFees [Fintype I] (E : I → I → Prop) (X : Table I d) (z : ℝ) : ℕ :=
  ∑ v, ∑ u, if E u v then badCount (Residual.corrected (X u)*Residual.corrected (X v)) z else 0

def rent [Fintype I] (X : Table I d) (z : ℝ) : ℕ :=
  ∑ v, badCount (Residual.half (X v)) z

end BoundaryDomains.Minimum
