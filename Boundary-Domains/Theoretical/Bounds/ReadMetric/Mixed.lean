import Theoretical.Bounds.ReadMetric.BridgeMeans

/-! # The two mean squared distances inside a hard clique -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem mean_opposite (hp : 0 < p) {X : Label p → Space m}
    (hx : ∀ i j, ‖X i-X j‖^2 = within p h i j) (i j : Bool) (hij : i ≠ j) :
    meanDist X X i j = 1 - 2 * reserve p + h := by
  simp [meanDist,hx,within,hij]
  field_simp

theorem same_row (hp : 1 < p) {X : Label p → Space m}
    (hx : ∀ i j, ‖X i-X j‖^2 = within p h i j) (i : Bool) (a : Fin p) :
    (∑ b : Fin p, ‖X (i,a)-X (i,b)‖^2) = (p:ℝ)-1/2 := by
  have h₁ : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp)
  rw [← sum_erase_add _ _ (mem_univ a),sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  rw [sum_congr rfl (g := fun _ => 1 + 1 / (2 * ((p:ℝ)-1))) (by
    intro b hb
    simp [hx,within,(mem_erase.mp hb).1.symm])]
  rw [sum_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  field_simp
  ring

theorem mean_same (hp : 1 < p) {X : Label p → Space m}
    (hx : ∀ i j, ‖X i-X j‖^2 = within p h i j) (i : Bool) :
    meanDist X X i i = 1 - 2 * reserve p := by
  simp [meanDist,same_row hp hx,reserve]
  field_simp
  ring

theorem decoded_norm (hp : 1 < p) (hh : 0 < h) {X : Label p → Space m}
    (hx : ∀ i j, ‖X i-X j‖^2 = within p h i j) : ‖decoded h X‖ = 1 := by
  have he := signed_mean hh X X
  rw [mean_opposite (by omega : 0 < p) hx _ _ Bool.false_ne_true,
    mean_opposite (by omega : 0 < p) hx _ _ (Ne.symm Bool.false_ne_true),
    mean_same hp hx,mean_same hp hx,real_inner_self_eq_norm_sq] at he
  have hn : ‖decoded h X‖^2 = 1 := by
    apply mul_left_cancel₀ (show (2:ℝ) * h ≠ 0 by positivity)
    linarith
  nlinarith [norm_nonneg (decoded h X)]

end BoundaryDomains.Bounds.Bridge
