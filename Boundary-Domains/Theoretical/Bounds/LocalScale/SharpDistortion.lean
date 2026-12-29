import Statement.Bounds.LocalScale.CloseScale
import Theoretical.Bounds.SoftDistance.MeanSquare

/-! # Sharp off-diagonal and squared-distance constants near a simplex -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Matrix Finset Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} [Fintype V] {d m Δ s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

theorem lifted_lower [Nonempty V] (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ) (v : V) :
    1/2-(Φ^2-1)/2 ≤ energy (lifted X v) := by
  have hu := (translation_bounds hΦ hx).2
  have hv := (distance_total hΦ hx v).1
  rw [centered_distance] at hv
  have hn : (0:ℝ) < Fintype.card V := by positivity
  rw [lifted,augment_energy,Real.sq_sqrt (by positivity)]
  have h := div_mul_cancel₀ 1 (show 2*(Fintype.card V : ℝ) ≠ 0 by positivity)
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [h,hu,hv]

theorem sharp_lifted_cross [Nonempty V] (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ)
    (u v : V) (h : u ≠ v) : |pair (lifted X u) (lifted X v)| ≤ Φ^2-1 := by
  have hl := lifted_diff X u v
  rw [energy_diff (lifted X u)] at hl
  have hu := lifted_lower hΦ hx u
  have hv := lifted_lower hΦ hx v
  have hu' := (abs_le.mp (lifted_bound hΦ hx u)).2
  have hv' := (abs_le.mp (lifted_bound hΦ hx v)).2
  obtain ⟨ha,hb⟩ := hx u v h
  rw [abs_le]
  constructor <;> linarith

theorem sharp_height (hΦ : 1 ≤ Φ) (he : 0 < ε) (Δ : ℕ) :
    let b := (Δ:ℝ)+1
    let m := (closeOrder Δ Φ ε:ℝ)
    let η := b/(m-b)
    0 < η ∧ 2*η*(Φ^2-1) ≤ ε/3 ∧
      (((1*(1+1*Δ):ℕ):ℝ)*(1+1/η)) ≤ m := by
  let m := (closeOrder Δ Φ ε:ℝ)
  let b := (Δ:ℝ)+1
  have hh : b*(2+6*(Φ^2-1)/ε) ≤ m := Nat.le_ceil _
  have hb : 0 < b := by unfold b; positivity
  have hg : 0 ≤ Φ^2-1 := by nlinarith
  have hm : 0 < m-b := by
    have hs : 0 ≤ 6*(Φ^2-1)/ε := by positivity
    nlinarith
  refine ⟨div_pos hb hm,?_,?_⟩
  · change 2*(b/(m-b))*(Φ^2-1) ≤ ε/3
    field_simp at hh ⊢
    nlinarith
  · change (((1*(1+1*Δ):ℕ):ℝ)*(1+1/(b/(m-b)))) ≤ m
    push_cast
    simp only [one_mul]
    rw [add_comm 1 (Δ:ℝ)]
    change b*(1+1/(b/(m-b))) ≤ m
    rw [div_div_eq_mul_div]
    exact le_of_eq (by field_simp; ring)

end BoundaryDomains.Bounds.Local
