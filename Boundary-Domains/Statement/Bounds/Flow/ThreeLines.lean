import Statement.Bounds.Flow.FlowData
import Statement.Foundations.Experiments.JoinData

/-! # Two orthogonal coordinate lines and their bisector -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

def oneEdge : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := by constructor; rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
  loopless := by constructor; intro u; simp; omega

def threeLines : Table (Fin 3) 2 :=
  ![!![1,0;0,0],!![0,0;0,1],!![1/2,1/2;1/2,1/2]]

end BoundaryDomains.Bounds.Flow
