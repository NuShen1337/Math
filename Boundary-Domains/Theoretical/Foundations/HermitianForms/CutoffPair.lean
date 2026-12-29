import Theoretical.Foundations.HermitianForms.PairEnergy

/-! # Spectral cutoff at two thirds, with separate row and column losses -/

noncomputable section
namespace BoundaryDomains.Forms

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix RankCost
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {ι : Type*}

theorem outside_mass {Y : Sq d} (h : Y.IsHermitian)
    (hp : (1+Y).PosSemidef) (hm : (1-Y).PosSemidef) (s : Finset (Fin d)) :
    (∑ i, ∑ j, if i ∈ s ∨ j ∈ s then Complex.normSq (Y i j) else 0) ≤ 2*(s.card:ℝ) := by
  let f (i j : Fin d) := if i ∈ s then Complex.normSq (Y i j) else 0
  have hrow : (∑ i, ∑ j, f i j) ≤ (s.card : ℝ) := by
    simp only [f,← Finset.ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    simpa using sum_le_sum (s := s) fun i _ => contractive_row h hp hm i
  have hcell (i j : Fin d) :
      (if i ∈ s ∨ j ∈ s then Complex.normSq (Y i j) else 0) ≤ f i j + f j i := by
    unfold f
    rw [norm_symmetric h i j]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [hi,hj,Complex.normSq_nonneg]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hcell i j).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i),two_mul]
  exact add_le_add hrow hrow

theorem cutoff_count (a : Fin d → ℝ) :
    ((univ.filter fun i => 2/3 < a i).card:ℝ) ≤ 9*∑ i, (a i-1/3)^2 := by
  rw [Finset.mul_sum,← sum_boole]
  refine sum_le_sum fun i _ => ?_
  split
  · next hi => nlinarith
  · positivity

theorem cutoff_square (Y : Sq d) (a : Fin d → ℝ) (ha : ∀ i, a i < 1) :
    let s := univ.filter fun i => 2/3 < a i
    (∑ i, ∑ j, if i ∈ s ∨ j ∈ s then 0 else Complex.normSq (Y i j)) ≤
      9*∑ i, ∑ j, (1-a i)*(1-a j)*Complex.normSq (Y i j) := by
  intro s
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg
      (sub_nonneg.mpr (ha i).le) (sub_nonneg.mpr (ha j).le)) (Complex.normSq_nonneg _))
  · next hij =>
      simp only [s,mem_filter,mem_univ,true_and,not_or,not_lt] at hij
      rw [← mul_assoc (9:ℝ)]
      exact le_mul_of_one_le_left (Complex.normSq_nonneg _)
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hij.1) (sub_nonneg.mpr hij.2)])

theorem cutoff_energy {Y : Sq d} (h : Y.IsHermitian) (hp : (1+Y).PosSemidef)
    (hm : (1-Y).PosSemidef) (a : Fin d → ℝ) (ha : ∀ i, a i < 1) :
    trSquare Y ≤ 9*(∑ i, ∑ j, (1-a i)*(1-a j)*Complex.normSq (Y i j)) +
      18*(∑ i, (a i-1/3)^2) := by
  let s := univ.filter fun i => 2/3 < a i
  rw [square_norm h]
  refine le_trans ?_ (add_le_add (cutoff_square Y a ha) ((outside_mass h hp hm s).trans ?_))
  · simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    change Complex.normSq (Y i j) ≤ (if i ∈ s ∨ j ∈ s then 0 else Complex.normSq (Y i j)) +
      (if i ∈ s ∨ j ∈ s then Complex.normSq (Y i j) else 0)
    split <;> simp
  · have hc : (s.card:ℝ) ≤ 9*∑ i, (a i-1/3)^2 := cutoff_count a
    linarith

end BoundaryDomains.Forms
