import Theoretical.Inverse.Amplification.MatrixEnergy

/-! # A finite bound for the left action on matrix entries -/

noncomputable section
namespace BoundaryDomains.Tracial

open scoped Classical

open Finset Matrix Filter Topology

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {K : Type} [Fintype K]

theorem FiniteFactor.length_sum (F : FiniteFactor τ) {I : Type}
    (s : Finset I) (a : I → R) :
    lengthTwo τ (∑ i ∈ s, a i) ≤ ∑ i ∈ s, lengthTwo τ (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [(F.length_zero 0).mpr rfl]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (F.length_add _ _).trans (add_le_add le_rfl ih)

theorem FiniteFactor.product_entry (F : FiniteFactor τ) (X Y : Matrix K K R) (i j : K) :
    squareTwo τ ((X*Y) i j) ≤
      (∑ k, (leftNorm τ (X i k))^2) * ∑ k, squareTwo τ (Y k j) := by
  have hh : lengthTwo τ ((X*Y) i j) ≤
      ∑ k, leftNorm τ (X i k) * lengthTwo τ (Y k j) := by
    rw [Matrix.mul_apply]
    refine (F.length_sum _ _).trans ?_
    exact sum_le_sum fun _ _ => F.leftNorm_bound _ _
  rw [← F.length_sq]
  have ht := Finset.sum_mul_sq_le_sq_mul_sq univ (fun k => leftNorm τ (X i k))
    (fun k => lengthTwo τ (Y k j))
  simp only [F.length_sq] at ht
  exact (pow_le_pow_left₀ (nonneg_length _ _) hh 2).trans ht

theorem FiniteFactor.matrix_bounded (F : FiniteFactor τ) (X : Matrix K K R) :
    ∃ C : ℝ, ∀ Y, squareTwo (matrixTrace τ K) (X*Y) ≤ C * squareTwo (matrixTrace τ K) Y := by
  let c (i : K) := ∑ k, (leftNorm τ (X i k))^2
  refine ⟨∑ i, c i,?_⟩
  intro Y
  let d (j : K) := ∑ k, squareTwo τ (Y k j)
  have hu : (∑ i, ∑ j, squareTwo τ ((X*Y) i j)) ≤ ∑ i, ∑ j, c i * d j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => F.product_entry X Y i j
  have hy : ∑ j, d j = ∑ i, ∑ j, squareTwo τ (Y i j) := Finset.sum_comm
  rw [← Finset.sum_mul_sum,hy] at hu
  rw [F.matrix_energy,F.matrix_energy,mul_left_comm (∑ i, c i)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end BoundaryDomains.Tracial
