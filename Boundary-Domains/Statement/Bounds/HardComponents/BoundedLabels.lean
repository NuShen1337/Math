import Statement.Bounds.Geometry.WorstData
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # The two underlying graphs and their hard components -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

def Test.graph (A : Test V s Δ) : SimpleGraph V where
  Adj u v := v ∈ A.adj u
  symm := ⟨A.symmetric⟩
  loopless := ⟨A.loopless⟩

def Test.hardGraph (A : Test V s Δ) : SimpleGraph V where
  Adj u v := v ∈ A.adj u ∧ A.fixed u v = true
  symm := ⟨fun u v h => ⟨A.symmetric _ _ h.1,(A.fixed_symm v u).trans h.2⟩⟩
  loopless := ⟨fun u h => A.loopless u h.1⟩

def component [Fintype V] (H : SimpleGraph V) (u : V) : Finset V :=
  univ.filter (H.Reachable u)

def point (x : Block ℝ d 1) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (x.col 0)

end BoundaryDomains.Bounds.Worst
