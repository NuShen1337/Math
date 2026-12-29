import Statement.Bounds.Petersen.IncidenceData
import Theoretical.Bounds.Petersen.SingleWeights
import Theoretical.Bounds.Weights.CompleteParameters

/-! # Finite incidence counts and the two matrix identities -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Weighted
open scoped Matrix

theorem incidence_counts :
    (∀ i, ∑ a, occurs i a = 2) ∧ (∀ a, ∑ i, occurs i a = 4) ∧
    (∀ i j, single i j + ∑ a, occurs i a * occurs j a = 1 + if i=j then 3 else 0) ∧
    (∀ a b, ∑ i, occurs i a * occurs i b = 1 + if a=b then 3 else 0) := by
  decide

theorem incidence_products :
    basic = whole 10 - incidence * incidenceᵀ + (3:ℝ) • (1 : Block ℝ 10 10) ∧
    incidenceᵀ * incidence = whole 5 + (3:ℝ) • (1 : Block ℝ 5 5) := by
  obtain ⟨_,_,h,h'⟩ := incidence_counts
  constructor
  · ext i j
    have hc : (single i j:ℝ) + ∑ a, (occurs i a:ℝ)*occurs j a =
        1 + if i=j then 3 else 0 := by exact_mod_cast h i j
    simp only [basic,whole,incidence,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split_ifs at * <;> linarith
  · ext i j
    have hc : ∑ a, (occurs a i:ℝ)*occurs a j =
        1 + if i=j then 3 else 0 := by exact_mod_cast h' i j
    simp only [whole,incidence,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,
      Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split_ifs at * <;> linarith

theorem incidence_degrees :
    (∀ i, ∑ a, incidence i a = 2) ∧ (∀ a, ∑ i, incidence i a = 4) ∧
    (∀ i, ∑ j, basic i j = 5) := by
  exact ⟨fun i => by unfold incidence; simp only [Matrix.of_apply]; exact_mod_cast incidence_counts.1 i,
    fun a => by unfold incidence; simp only [Matrix.of_apply]; exact_mod_cast incidence_counts.2.1 a,
    fun i => by unfold basic; simp only [Matrix.of_apply]; exact_mod_cast row_sum i⟩

theorem incidence_sums (x : Fin 5 → ℝ) (y : Fin 10 → ℝ) :
    (∑ i, (incidence *ᵥ x) i) = 4 * ∑ a, x a ∧
    (∑ a, (incidenceᵀ *ᵥ y) a) = 2 * ∑ i, y i := by
  constructor
  · simp only [mulVec,dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,incidence_degrees.2.1]
    rw [Finset.mul_sum]
  · simp only [mulVec,dotProduct,transpose_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,incidence_degrees.1]
    rw [Finset.mul_sum]

theorem constant_moment {k : ℕ} (x : Fin k → ℝ) :
    whole k *ᵥ x = fun _ => ∑ i, x i := by
  ext i
  simp [mulVec,dotProduct,whole]

end BoundaryDomains.Bounds.Petersen
