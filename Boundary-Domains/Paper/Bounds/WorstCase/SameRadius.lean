import Theoretical.Bounds.WorstCase.FreshPoints

/-! # Padding by orthogonal axes of the original squared radius -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V : Type} {d k : ℕ} {γ Φ : ℝ}

theorem fresh_radius (x : Block ℝ d 1) (i j : Fin k) {a : ℝ} (ha : 0 ≤ a) :
    pair (withColor x i 0) (withColor 0 j a) = 0 ∧
    energy (withColor x i 0 - withColor 0 j a) = energy x + a/4 := by
  have h : pair (withColor x i 0) (withColor 0 j a) = 0 := by
    simp [pair,trace,Matrix.mul_apply,withColor,Fin.sum_univ_add,
      Fin.append_left,Fin.append_right]
  refine ⟨h,?_⟩
  rw [energy_diff,h,energy,energy,withColor_pair x x i i (le_refl 0),
    withColor_pair 0 0 j j ha]
  simp [energy,pair]

theorem same_radius (k : ℕ) (X : V → Block ℝ d 1) (h : Aspect X Φ)
    (hg : 0 ≤ γ) (ht : γ ≤ Φ^2-1) (hr : ∀ i, energy (X i) = 1/2+γ/4) :
    ∃ Y : V ⊕ Fin k → Block ℝ (d+(k+1)) 1, Aspect Y Φ ∧
      (∀ v, energy (Y v) = 1/2+γ/4) ∧
      (∀ u v, energy (Y (.inl u) - Y (.inl v)) = energy (X u - X v)) ∧
      (∀ u j, pair (Y (.inl u)) (Y (.inr j)) = 0 ∧
        energy (Y (.inl u) - Y (.inr j)) = 1+γ/2) ∧
      ∀ i j, i ≠ j → pair (Y (.inr i)) (Y (.inr j)) = 0 ∧
        energy (Y (.inr i) - Y (.inr j)) = 1+γ/2 := by
  let Y : V ⊕ Fin k → Block ℝ (d+(k+1)) 1 :=
    Sum.elim (fun v => withColor (X v) 0 0) (fun j => withColor 0 j.succ (2+γ))
  have ha : 0 ≤ 2+γ := by linarith
  have hy (u v) : energy (Y (.inl u) - Y (.inl v)) = energy (X u - X v) := by
    simp [Y,withColor_energy _ _ _ _ (le_refl 0)]
  have hm (u j) : pair (Y (.inl u)) (Y (.inr j)) = 0 ∧
      energy (Y (.inl u)-Y (.inr j)) = 1+γ/2 := by
    obtain ⟨hc,he⟩ := fresh_radius (X u) 0 (Fin.succ j) ha
    refine ⟨hc,he.trans ?_⟩
    rw [hr]
    ring
  have hn (i j : Fin k) (hij : i ≠ j) : pair (Y (.inr i)) (Y (.inr j)) = 0 ∧
      energy (Y (.inr i) - Y (.inr j)) = 1+γ/2 := by
    have hne := Fin.succ_injective k |>.ne hij
    dsimp only [Y, Sum.elim_inr]
    rw [withColor_pair _ _ _ _ ha,withColor_energy _ _ _ _ ha,ite_eq_right hne,ite_eq_right hne]
    simp [energy,pair]
    ring
  refine ⟨Y,?_,?_,hy,hm,hn⟩
  · have h₀ : 1 ≤ 1+γ/2 ∧ 1+γ/2 ≤ Φ^2 := by constructor <;> linarith
    rintro (u|i) (v|j) hne
    · rw [hy]
      exact h u v (fun e => hne (congrArg Sum.inl e))
    · rw [(hm u j).2]
      exact h₀
    · rw [← neg_sub]
      simp only [energy,pair,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
      change 1 ≤ energy (Y (.inl v) - Y (.inr i)) ∧ energy (Y (.inl v) - Y (.inr i)) ≤ Φ^2
      rw [(hm v i).2]
      exact h₀
    · rw [(hn i j (fun e => hne (congrArg Sum.inr e))).2]
      exact h₀
  · rintro (u|j)
    · dsimp only [Y, Sum.elim_inl, energy]
      rw [withColor_pair _ _ _ _ (le_refl 0)]
      simpa [energy] using hr u
    · dsimp only [Y, Sum.elim_inr, energy]
      rw [withColor_pair _ _ _ _ ha]
      simp [pair]
      ring

end BoundaryDomains.Bounds.Worst
