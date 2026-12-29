import Theoretical.Bounds.WorstCase.TestCost
import Theoretical.Bounds.Distances.ColorEnergy

/-! # Enlarging a point table while respecting the aspect bound on all pairs -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

theorem fresh_point (x : Block ℝ d 1) (i j : Fin k) :
    energy (withColor x i 0 - withColor 0 j 2) = energy x + 1/2 := by
  have h : pair (withColor x i 0) (withColor 0 j 2) = 0 := by
    simp [pair,trace,Matrix.mul_apply,withColor,Fin.sum_univ_add,
      Fin.append_left,Fin.append_right]
  rw [energy_diff,h,energy,energy,withColor_pair x x i i (le_refl 0),
    withColor_pair 0 0 j j (by norm_num : (0:ℝ) ≤ 2)]
  simp [energy,pair]
  ring

theorem fresh_table (k : ℕ) (X : V → Block ℝ d 1) (h : Aspect X Φ)
    (hr : ∀ v, 1 ≤ energy (X v)+1/2 ∧ energy (X v)+1/2 ≤ Φ^2) (hp : 1 < Φ) :
    ∃ (m : ℕ) (Y : V ⊕ Fin k → Block ℝ m 1), Aspect Y Φ ∧
      ∀ u v, energy (Y (.inl u) - Y (.inl v)) = energy (X u - X v) := by
  let Y : V ⊕ Fin k → Block ℝ (d+(k+1)) 1 :=
    Sum.elim (fun v => withColor (X v) 0 0) (fun j => withColor 0 j.succ 2)
  have hy (u v) : energy (Y (.inl u) - Y (.inl v)) = energy (X u - X v) := by
    simp [Y,withColor_energy _ _ _ _ (le_refl 0)]
  refine ⟨_,Y,?_,hy⟩
  rintro (u|i) (v|j) hne
  · rw [hy]
    exact h u v (fun he => hne (by rw [he]))
  · change 1 ≤ energy (withColor (X u) 0 0 - withColor 0 j.succ 2) ∧
      energy (withColor (X u) 0 0 - withColor 0 j.succ 2) ≤ Φ^2
    rw [fresh_point]
    exact hr u
  · have ht : energy (Y (.inr i)-Y (.inl v)) = energy (X v)+1/2 := by
      rw [← neg_sub]
      simp only [energy,pair,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
      exact fresh_point (X v) 0 i.succ
    rw [ht]
    exact hr v
  · have hn : i.succ ≠ j.succ := fun he => hne (congrArg Sum.inr (Fin.succ_injective _ he))
    have ht : energy (Y (.inr i)-Y (.inr j)) = 1 := by
      simp [Y,withColor_energy _ _ _ _ (by norm_num : (0:ℝ) ≤ 2),hn,energy_zero]
    rw [ht]
    exact ⟨le_rfl,by nlinarith⟩

end BoundaryDomains.Bounds.Worst
