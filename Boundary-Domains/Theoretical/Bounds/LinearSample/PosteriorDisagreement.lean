import Statement.Bounds.LocalMaps.MapData
import Theoretical.Bounds.Binary.ChainCost
import Theoretical.Bounds.Binary.RevealSum
import Theoretical.Bounds.Compression.Energy

/-! # The two posterior samples differ only in their predicted biases -/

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

theorem replica_sq (f : Fin K → ℝ) :
    (∑ z, f z / Real.sqrt K)^2 ≤ ∑ z, (f z)^2 := by
  by_cases h : K = 0
  · subst K
    simp
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin K => (1 : ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  rw [← Finset.sum_div,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    div_le_iff₀ (by positivity : (0:ℝ) < K),mul_comm _ (K:ℝ)]
  exact ht

theorem sample_cell (hm : 0 < m) (w p : Weight (Grid m k K)) (x : Word (Grid m k K))
    (i : Fin m) (j : Fin k) :
    m*‖(sample p x - sample w x) i j‖^2 ≤
      ∑ z, (bias w (i,j,z) x - bias p (i,j,z) x)^2 := by
  rw [Real.norm_eq_abs,sq_abs,Matrix.sub_apply,sample,sample,of_apply,of_apply,← sub_div,
    div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),
    ← sum_sub_distrib]
  simp only [← sub_div,signal,sub_sub_sub_cancel_left]
  exact replica_sq (fun z => bias w (i,j,z) x - bias p (i,j,z) x)

theorem sample_disagreement (hm : 0 < m) {w p : Weight (Grid m k K)}
    (hw : ∀ z, 0 < w z) (hp : ∀ z, 0 < p z) :
    m*moment w (fun x => energy (sample p x - sample w x)) ≤ 16*excess w p := by
  refine le_trans ?_ (chain_cost hw hp)
  rw [← moment_scale,← moment_sum w univ (fun a x => (bias w a x-bias p a x)^2)]
  refine moment_le hw fun x => ?_
  rw [energy_entries,Finset.sum_comm,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_le_sum fun j _ => sample_cell hm w p x i j

end BoundaryDomains.Bounds.Local
