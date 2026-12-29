import Statement.Bounds.Geometry.TestData
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Counts of diagonal and off-diagonal measurements -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {V : Type} {r : V → ℕ} {T : Finset (V × V)}

theorem edges_count (K : Type) [RCLike K] [FiniteDimensional ℝ K]
    (T : Finset (V × V)) (r : V → ℕ) :
    finrank ℝ ((a : T) → Block K (r a.val.1) (r a.val.2)) =
      ∑ a ∈ T, r a.1 * r a.2 * finrank ℝ K := by
  rw [finrank_pi_fintype]
  simp only [Block,finrank_matrix,Fintype.card_fin]
  exact Finset.sum_attach T (fun a => r a.1 * r a.2 * finrank ℝ K)

theorem real_count [Fintype V] (T : Finset (V × V)) (r : V → ℕ) :
    finrank ℝ (((v : V) → Sym2 (Fin (r v)) → ℝ) ×
      ((a : T) → Block ℝ (r a.val.1) (r a.val.2))) =
      (∑ v, r v * (r v+1) / 2) + ∑ a ∈ T, r a.1 * r a.2 := by
  classical
  rw [finrank_prod,edges_count,finrank_pi_fintype]
  simp only [finrank_pi,Sym2.card,Fintype.card_fin,Nat.choose_two_right,
    Nat.add_sub_cancel,finrank_self,mul_one]
  apply congrArg (· + ∑ a ∈ T, r a.1 * r a.2)
  apply Finset.sum_congr rfl
  intro v _
  rw [Nat.mul_comm]

theorem complex_count [Fintype V] (T : Finset (V × V)) (r : V → ℕ) :
    finrank ℝ (((v : V) → Block ℝ (r v) (r v)) ×
      ((a : T) → Block ℂ (r a.val.1) (r a.val.2))) =
      (∑ v, (r v)^2) + 2 * ∑ a ∈ T, r a.1 * r a.2 := by
  rw [finrank_prod,edges_count,finrank_pi_fintype]
  simp only [Block,finrank_matrix,Fintype.card_fin,finrank_self,mul_one,
    Complex.finrank_real_complex,sq,← Finset.sum_mul]
  rw [Nat.mul_comm _ 2]

end BoundaryDomains.Bounds.Reduction
