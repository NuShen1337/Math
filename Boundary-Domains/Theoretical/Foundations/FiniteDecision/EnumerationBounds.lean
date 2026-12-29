import Statement.Foundations.FiniteDecision.CircuitImages
import Theoretical.Foundations.FiniteDecision.GraphCode

/-! # A polynomial bound on the printed adjacency matrix -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Effective

theorem fields_size (p : Inversion) :
    p.vars ≤ (inversionCode p).length ∧ p.count ≤ (inversionCode p).length := by
  simp only [inversionCode,List.length_append,unit_length]
  omega

theorem vertex_cost {p : Inversion} {u : ℕ} (ha : p.vars ≤ u) (hb : p.count ≤ u) :
    11 * quotaBound (Fintype.card (Fin p.vars) + 1)
      (costBound (Fintype.card (Fin p.vars)) (Fintype.card (Fin p.count))) ≤ vertexBound u := by
  simp only [Fintype.card_fin,vertexBound,quotaBound,costBound]
  gcongr

theorem bounded_print {T : Graph} {p : Inversion}
    (hu : T.n ≤ 11 * quotaBound (Fintype.card (Fin p.vars) + 1)
      (costBound (Fintype.card (Fin p.vars)) (Fintype.card (Fin p.count)))) : hardLengths p T := by
  have h := hu.trans (vertex_cost (fields_size p).1 (fields_size p).2)
  rw [hardLengths,bitsBound,graph_length]
  exact Nat.add_le_add (Nat.succ_le_succ h) (Nat.mul_le_mul h h)

end BoundaryDomains.FiniteTest
