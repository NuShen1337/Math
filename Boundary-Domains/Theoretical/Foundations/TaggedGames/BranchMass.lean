import Statement.Foundations.TaggedGames.TaggedTest

/-! # Pushing question weights through the tag map -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem branch_pos {ι : Type} (tag : Fin m → ι) {x y : Fin m}
    (h : 0 < G.weight x y) : 0 < branchWeight G tag (tag x) (tag y) := by
  have hn (i j : Fin m) : 0 ≤
      (if tag i = tag x ∧ tag j = tag y then (G.weight i j : ℝ) else 0) := by
    split
    · exact_mod_cast G.nonneg _ _
    exact le_rfl
  apply sum_pos' (fun i _ => sum_nonneg (fun j _ => hn i j))
  refine ⟨x,mem_univ _,sum_pos' (fun j _ => hn x j) ⟨y,mem_univ _,?_⟩⟩
  simp only [and_self,ite_true]
  exact_mod_cast h

theorem branch_average {ι : Type} [Fintype ι] (G : Arena m n) (tag : Fin m → ι)
    (f : ι → ι → ℝ) : (∑ x, ∑ y, (G.weight x y : ℝ) * f (tag x) (tag y)) =
      ∑ i, ∑ j, branchWeight G tag i j * f i j := by
  classical
  unfold branchWeight
  simp only [sum_mul]
  rw [show (∑ i, ∑ j, ∑ x, ∑ y, (if tag x = i ∧ tag y = j then (G.weight x y : ℝ)
      else 0) * f i j) = ∑ x, ∑ y, ∑ i, ∑ j, (if tag x = i ∧ tag y = j then
      (G.weight x y : ℝ) else 0) * f i j from by
    rw [Finset.sum_comm_cycle]
    exact sum_congr rfl fun _ _ => Finset.sum_comm_cycle]
  simp [ite_and,ite_mul]

end BoundaryDomains.Effective
