import Theoretical.Bounds.RowMoments.SquaredMartingale

/-! # Bounding the second moment along any one partially exposed row -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
variable {r : A → Fin m} {c : A → ℝ} {f g : Word A → ℝ}

theorem weight_unit (hn : normalized r c) (a : A) : (c a)^2 ≤ 1 := by
  rw [← hn (r a)]
  simpa only [ite_true,eq_self] using single_le_sum
    (f:=fun b => (if r b = r a then c b else 0)^2) (fun b _ => sq_nonneg _) (mem_univ a)

theorem partial_second (hw : ∀ z, 0 < w z) (hn : normalized r c)
    (s : Finset A) (i : Fin m) :
    moment w (fun x => (running r c w s x i)^2) ≤ 4*mass w := by
  let d := fun a => if r a = i then c a else 0
  have hv : (∑ a ∈ s, (d a)^2) ≤ 1 := by
    rw [← hn i]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun a _ _ => sq_nonneg _)
  unfold running
  rw [squared_sum hw (fun a _ => d a) (fun _ _ _ _ => rfl)]
  calc
    _ ≤ ∑ a ∈ s, (d a)^2*4*mass w := by
      refine sum_le_sum fun a _ => ?_
      rw [← moment_const]
      refine moment_le hw fun x => ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (signal_square hw _ _) (sq_nonneg _)
    _ ≤ 4*mass w := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by norm_num) hv)
        (positive_mass hw).le

theorem slope_sq (hw : ∀ z, 0 < w z) (hn : normalized r c)
    (a : A) (x : Word A) :
    (slope r c w a x*signal w a x)^2 ≤
      32*(c a)^2*((prior r c w a x)^2 + 1) := by
  have hd : (c a*bias w a x)^2 ≤ 1 := by
    rw [mul_pow]
    exact le_trans (mul_le_of_le_one_right (sq_nonneg _) (bias_square hw a x)) (weight_unit hn a)
  have hv : (prior r c w a x - c a*bias w a x)^2 ≤ 2*((prior r c w a x)^2+1) := by
    nlinarith only [hd,sq_nonneg (prior r c w a x+c a*bias w a x)]
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (signal_square hw a x) (sq_nonneg _)).trans ?_
  unfold slope
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
    (show (0:ℝ) ≤ 4 by norm_num)).trans ?_
  exact le_of_eq (by ring)

end BoundaryDomains.Bounds.Local
