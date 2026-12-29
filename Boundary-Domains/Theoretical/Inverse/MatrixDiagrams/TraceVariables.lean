import Theoretical.Inverse.MatrixDiagrams.MeanSymbols
import Statement.Inverse.MatrixDiagrams.TraceRealization

/-! # Choosing bounded representatives simultaneously at every coordinate -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem trace_variables [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
    (M : MatrixEmbedding τ) :
    ∃ (b : R → ℕ) (T : ∀ i, Table (R × Bool) (M.dim i)),
      (∀ i, Feasible .complex (T i)) ∧ ∀ i r, eval (T i) (nameValue b r) = M.value r i := by
  have h (r : R) : ∃ b : ℕ, 0 < b ∧ ∀ i, ‖M.value r i‖ ≤ b := by
    obtain ⟨a,ha⟩ := M.bounded r
    obtain ⟨m,hm⟩ := exists_nat_gt (max 0 a)
    exact ⟨m,by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm),
      fun i => (ha i).trans ((le_max_right _ _).trans hm.le)⟩
  choose b hb ha using h
  choose U hu he using fun i r => scaled_midpoint (hb r) (ha r i)
  refine ⟨b,fun i p => U i p.1 p.2,fun i p => hu i p.1 p.2,fun i r => ?_⟩
  rw [names_eval]
  exact he i r

end BoundaryDomains.RankRing
