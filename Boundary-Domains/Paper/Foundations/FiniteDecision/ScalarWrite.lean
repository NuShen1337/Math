import Theoretical.Foundations.FiniteDecision.ZeroPrice
import Paper.Inverse.Recovery.GlobalRecovery
import Paper.Inverse.Shortening.Shortening

/-! # Lifting a complex solution to a table in eleven times its order -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [Fintype J] [Fintype V] (f : J → Expr V)
  {p : Fin (rows f).length → Row (Wires f)}

theorem write_model
    (h : ∀ j, ∀ {m : ℕ} (X : Table (Wires f) m), (p j).value X = eval X (shorten f j))
    (hm : 0 < m) (hs : HasModel .complex f m) :
    optimum .complex (globalEdge p) (11*m) 0 = globalQuota p := by
  have ht := global_exact (L := p) (shorten f) (fun j => h j) hm
  rw [strict_price,(zero_cost f hm).mpr hs] at ht
  exact (sub_eq_zero.mp ht).symm

end BoundaryDomains.FiniteTest
