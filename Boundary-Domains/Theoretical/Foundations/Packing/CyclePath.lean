import Theoretical.Foundations.Packing.CycleKernel
import Theoretical.Foundations.Packing.ProjectionAngle

/-! # The first possible excess column on a cycle of length 2k+1 -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix InnerProductGeometry Real
open scoped Matrix.Norms.L2Operator InnerProductSpace Real

variable {k d : ℕ} {z : ℝ}

theorem angle_along_path (A : Fin (k+1) → Square d) (B : Fin k → Square d)
    (hA : ∀ i, IsProjection (A i)) (hB : ∀ j, IsProjection (B j))
    (he : ∀ j : Fin k, ‖B j*A j.castSucc‖ ≤ z ∧ ‖B j*A j.succ‖ ≤ z)
    (hc : ‖A 0*A (Fin.last k)‖ ≤ z) (hz : z < 1)
    (x : Fin (k+1) → EuclideanSpace ℂ (Fin d)) (hne : x ≠ 0)
    (ha : ∀ i, toEuclideanLin (A i) (x i) = x i)
    (hb : ∀ j : Fin k, x j.castSucc - toEuclideanLin (B j) (x j.castSucc) =
      x j.succ - toEuclideanLin (B j) (x j.succ)) :
    π/2 ≤ (2*(k:ℝ)+1)*Real.arcsin z := by
  have hn0 : x 0 ≠ 0 := by
    intro h0
    apply hne
    funext i
    change x i = 0
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      by_contra hn
      apply residual_ne_zero (he i).2 (ha i.succ) hz hn
      rw [← hb i,ih,map_zero,sub_zero]
  have hn (i : Fin (k+1)) : x i ≠ 0 := by
    induction i using Fin.induction with
    | zero => exact hn0
    | succ i ih =>
      intro h0
      apply residual_ne_zero (he i).1 (ha i.castSucc) hz ih
      rw [hb i,h0,map_zero,sub_zero]
  have hstep (i : Fin k) :
      angle (x i.castSucc) (x i.succ) ≤ 2*Real.arcsin z := by
    let y := x i.castSucc - toEuclideanLin (B i) (x i.castSucc)
    have hl := angle_projected (hB i) (he i).1 (ha i.castSucc) hz (hn i.castSucc)
    have hr := angle_projected (hB i) (he i).2 (ha i.succ) hz (hn i.succ)
    rw [← hb i] at hr
    rw [angle_comm] at hl
    exact (angle_le_angle_add_angle _ y _).trans (by rw [two_mul]; exact add_le_add hl hr)
  have chain (i : Fin (k+1)) :
      angle (x 0) (x i) ≤ 2*(i.val:ℝ)*Real.arcsin z := by
    induction i using Fin.induction with
    | zero => simp [angle_self hn0]
    | succ i ih =>
      refine (angle_le_angle_add_angle _ (x i.castSucc) _).trans ?_
      refine (add_le_add ih (hstep i)).trans ?_
      simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)
  have hh := (angle_closing (hA 0) hc (ha 0) (ha (Fin.last k)) hn0 (hn _)).trans (chain _)
  rw [Real.arccos_eq_pi_div_two_sub_arcsin,Fin.val_last] at hh
  linarith

theorem excess_angle (A : Fin (k+1) → Square d) (B : Fin k → Square d)
    (hA : ∀ i, IsProjection (A i)) (hB : ∀ j, IsProjection (B j))
    (he : ∀ j : Fin k, ‖B j*A j.castSucc‖ ≤ z ∧ ‖B j*A j.succ‖ ≤ z)
    (hc : ‖A 0*A (Fin.last k)‖ ≤ z) (hz : z < 1)
    (h : k*d < (∑ i, (A i).rank) + ∑ j, (B j).rank) :
    π/2 ≤ (2*(k:ℝ)+1)*Real.arcsin z := by
  obtain ⟨u,hu,ha,hb⟩ := kernel_path A B hA hB h
  apply angle_along_path A B hA hB he hc hz (fun i => WithLp.toLp 2 (u i))
  · intro hx
    exact hu (funext fun i => congrArg WithLp.ofLp (congrFun hx i))
  · intro i
    exact congrArg (WithLp.toLp 2) (ha i)
  · intro i
    exact congrArg (WithLp.toLp 2) (hb i)

theorem below_jump (A : Fin (k+1) → Square d) (B : Fin k → Square d)
    (hA : ∀ i, IsProjection (A i)) (hB : ∀ j, IsProjection (B j))
    (he : ∀ j : Fin k, ‖B j*A j.castSucc‖ ≤ z ∧ ‖B j*A j.succ‖ ≤ z)
    (hc : ‖A 0*A (Fin.last k)‖ ≤ z)
    (hz : z < Real.sin (π/(2*(2*(k:ℝ)+1)))) :
    (∑ i, (A i).rank) + ∑ j, (B j).rank ≤ k*d := by
  by_contra! h
  have hb := excess_angle A B hA hB he hc (hz.trans_le (Real.sin_le_one _)) h
  have hn : -1 ≤ z := le_trans (by norm_num : (-1:ℝ) ≤ 0) ((norm_nonneg _).trans hc)
  have ht := Real.arcsin_lt_arcsin hn hz (Real.sin_le_one _)
  have hk : 0 < 2*(2*(k:ℝ)+1) := by positivity
  rw [Real.arcsin_sin (by linarith [Real.pi_pos,show 0 ≤ π/(2*(2*(k:ℝ)+1)) by positivity])
    (by rw [div_le_iff₀ hk]; nlinarith [Real.pi_pos,show 0 ≤ (k:ℝ)*π by positivity])] at ht
  rw [lt_div_iff₀ hk] at ht
  linarith

end BoundaryDomains.Cycle
