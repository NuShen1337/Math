import Theoretical.Inverse.Amplification.MatrixReadings

/-! # The squared trace length as a sum over entries -/

noncomputable section
namespace BoundaryDomains.Tracial

open scoped Classical

open Finset Matrix Filter Topology

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {K : Type} [Fintype K]

theorem FiniteFactor.matrix_energy (F : FiniteFactor τ) (X : Matrix K K R) :
    squareTwo (matrixTrace τ K) X =
      (Fintype.card K:ℝ)⁻¹ * ∑ i, ∑ j, squareTwo τ (X i j) := by
  rw [squareTwo,matrixTrace_re,RankRing.mtrace]
  simp only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,F.sum_trace,Complex.re_sum]
  rw [Finset.sum_comm]
  rfl

theorem FiniteFactor.matrix_nonneg (F : FiniteFactor τ) (X : Matrix K K R) :
    0 ≤ squareTwo (matrixTrace τ K) X := by
  rw [F.matrix_energy]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => F.nonneg _)

theorem FiniteFactor.matrix_entry (F : FiniteFactor τ) (X : Matrix K K R) (i j : K) :
    (Fintype.card K:ℝ)⁻¹ * squareTwo τ (X i j) ≤ squareTwo (matrixTrace τ K) X := by
  rw [F.matrix_energy]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hj : squareTwo τ (X i j) ≤ ∑ k, squareTwo τ (X i k) :=
    single_le_sum (fun k _ => F.nonneg (X i k)) (mem_univ j)
  exact hj.trans (single_le_sum (fun l _ =>
    sum_nonneg fun k _ => F.nonneg (X l k)) (mem_univ i))

theorem FiniteFactor.matrix_faithful [Nonempty K] (F : FiniteFactor τ) (X : Matrix K K R) :
    squareTwo (matrixTrace τ K) X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    apply (F.faithful _).mp
    have hb := F.matrix_entry X i j
    rw [h] at hb
    exact le_antisymm (nonpos_of_mul_nonpos_right hb (by positivity)) (F.nonneg _)
  · rintro rfl
    rw [F.matrix_energy]
    simp [(F.faithful 0).mpr rfl]

end BoundaryDomains.Tracial
