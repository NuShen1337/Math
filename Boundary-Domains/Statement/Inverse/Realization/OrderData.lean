import Statement.Inverse.Programs.ProgramData
import Statement.Inverse.AverageOrders.MultiplierData
import Statement.Inverse.Construction.Definitions

/-! # Fixed-order properties of the graph assigned to a list -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

structure Compiled [Fintype J] {W : Type} [Fintype W] (f : J → Expr V)
    (G : SimpleGraph W) (q : ℕ) (K ρ : ℝ) : Prop where
  factor : 1 ≤ K
  radius : 0 < ρ
  cap : ∀ {z : ℝ}, 0 ≤ z → z ≤ ρ → envelope .complex G.Adj z ≤ q
  strictValue : ∀ F, (q:ℝ) - strict F G.Adj = best F f 0
  strictWrite : ∀ (F : Coeff) (d : ℕ), 0 < d →
    (q:ℝ) - optimum F G.Adj (11*(d*Factor.multiplier F)) 0 ≤ price F f d 0
  read : ∀ {z : ℝ} {D : ℕ}, 0 ≤ z → z ≤ ρ → Reaches .complex G.Adj z q D →
    ∃ d, 0 < d ∧ D = 11*d ∧ price .complex f d (K*z) = 0
  write : ∀ {z : ℝ} {d : ℕ}, 0 ≤ z → z ≤ ρ → 0 < d → price .complex f d (z/K) = 0 →
    Reaches .complex G.Adj z q (11*d)

end BoundaryDomains.Program
