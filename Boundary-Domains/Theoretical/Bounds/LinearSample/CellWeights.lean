import Statement.Bounds.LocalMaps.MapData
import Theoretical.Bounds.RowMoments.FourthBound
import Theoretical.Bounds.Compression.Energy

/-! # Replicated coefficients sum to one on each row -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}

theorem vector_energy (q : Block ℝ k 1) : energy q = ∑ j, (q j 0)^2 := by
  rw [energy_entries,Fintype.sum_unique]
  simp [Real.norm_eq_abs]

theorem cell_weight_bound (hq : energy q = 1) (a : Grid m k K) :
    (coefficient q a)^2 ≤ 1/(K:ℝ) := by
  rw [vector_energy] at hq
  unfold coefficient
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← hq]
  exact single_le_sum (f:=fun j => (q j 0)^2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem cell_weights (m : ℕ) (hK : 0 < K) (hq : energy q = 1) :
    normalized (A:=Grid m k K) Prod.fst (coefficient q) := by
  intro i
  rw [vector_energy] at hq
  have step (i' : Fin m) : (∑ a : Fin k × Fin K,
      (if i' = i then q a.1 0 / Real.sqrt K else 0)^2) = if i' = i then 1 else 0 := by
    by_cases h : i' = i
    · simp only [h,ite_true,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      have hp : (K:ℝ) ≠ 0 := by positivity
      simp only [mul_div_cancel₀ _ hp,hq]
    simp [h]
  rw [Fintype.sum_prod_type]
  simp only [coefficient,step]
  simp

end BoundaryDomains.Bounds.Local
