import Theoretical.Bounds.LinearSample.CellWeights
import Theoretical.Bounds.LocalMaps.NormTriangle

/-! # From conditional signs to a linear image -/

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

theorem running_sample (w : Weight (Grid m k K)) (x : Word (Grid m k K))
    (q : Block ℝ k 1) (i : Fin m) :
    (sample w x * q) i 0 =
      running Prod.fst (coefficient q) w univ x i / Real.sqrt m := by
  have step (i' : Fin m) : (∑ a : Fin k × Fin K,
      (if i' = i then q a.1 0 / Real.sqrt K else 0) * signal w (i',a) x) =
      if i' = i then ∑ j, ∑ z, q j 0 / Real.sqrt K * signal w (i,j,z) x else 0 := by
    by_cases h : i' = i
    ·
      subst i'
      simp [Fintype.sum_prod_type]
    · simp [h]
  rw [Matrix.mul_apply,running,Fintype.sum_prod_type]
  simp only [sample,of_apply,coefficient,step,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  apply congrArg (fun t => t / Real.sqrt m)
  exact sum_congr rfl fun z _ => by ring

theorem sample_energy (w : Weight (Grid m k K)) (x : Word (Grid m k K))
    (q : Block ℝ k 1) :
    energy (sample w x * q) =
      (∑ i, (running Prod.fst (coefficient q) w univ x i)^2) / m := by
  simp only [vector_energy,running_sample,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.sum_div]

theorem sample_bound (hm : 0 < m) (hK : 0 < K) (hq : energy q = 1)
    {w : Weight (Grid m k K)} (hw : ∀ z, 0 < w z) :
    m*moment w (fun x => (len (sample w x * q)-1)^2) ≤
      320*mass w+32*(1/(K:ℝ))*excess w (fun _ => 1) := by
  have hb := squared_error hw (cell_weights m hK hq) (cell_weight_bound hq) (by positivity)
  have h : (0:ℝ) < m := by positivity
  refine (mul_le_mul_iff_right₀ h).mp (le_trans ?_ hb)
  rw [← mul_assoc,← sq,← moment_scale]
  refine moment_le hw fun x => ?_
  refine (mul_le_mul_of_nonneg_left (len_loss _) (sq_nonneg _)).trans ?_
  rw [sample_energy,← mul_pow,mul_sub,mul_div_cancel₀ _ h.ne',mul_one]

end BoundaryDomains.Bounds.Local
