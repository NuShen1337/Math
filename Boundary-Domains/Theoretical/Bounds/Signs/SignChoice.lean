import Theoretical.Bounds.Signs.SignTail

/-! # Choosing one word with small correlation against every earlier word -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem budget_ineq (k : ℕ) (u : ℝ)
    (h : 2*(k:ℝ) < Real.exp (L*(u^2/2))) :
    (k:ℝ) * (2 * (Fintype.card (Word L):ℝ) * Real.exp (L*(u^2/2))) <
      (Fintype.card (Word L):ℝ) * Real.exp (L*u^2) := by
  have hp : 0 < (Fintype.card (Word L):ℝ) := by positivity
  have hh := mul_lt_mul_of_pos_right h (mul_pos hp (Real.exp_pos (L*(u^2/2))))
  have he : Real.exp (L*u^2) = Real.exp (L*(u^2/2))*Real.exp (L*(u^2/2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  linarith

theorem fresh_word (S : Finset V) (g : V → Word L) (hu : 0 < u)
    (h : 2*(S.card:ℝ) < Real.exp (L*(u^2/2))) :
    ∃ y : Word L, ∀ v ∈ S, |correlation (g v) y| < (L:ℝ)*u := by
  have ht : (∑ y : Word L, ∑ v ∈ S, potential u (g v) y) <
      ∑ _ : Word L, Real.exp (L*u^2) := by
    rw [sum_comm,Finset.sum_const,card_univ,nsmul_eq_mul]
    refine lt_of_le_of_lt (sum_le_sum fun v _ => weight_bound u (g v)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact budget_ineq S.card u h
  obtain ⟨y,_,hy⟩ := Finset.exists_lt_of_sum_lt ht
  exact ⟨y,fun v hv => correlation_small hu ((single_le_sum
    (f := fun v => potential u (g v) y) (fun _ _ => weight_nonneg _ _ _) hv).trans_lt hy)⟩

end BoundaryDomains.Bounds.Anchor
