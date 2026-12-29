import Statement.Bounds.LocalMaps.MapProblem
import Theoretical.Bounds.Weights.Ports
import Theoretical.Bounds.LinearSample.CellWeights

/-! # Centered second moments with no loss on an equilateral set -/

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
variable [Fintype V] {d s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

theorem translate_diff (X : V → Block ℝ d 1) (u v : V) :
    translate X u-translate X v = X u-X v := by
  exact sub_sub_sub_cancel_right _ _ _

theorem translate_zero [Nonempty V] (X : V → Block ℝ d 1) : ∑ v, translate X v = 0 := by
  have hn : (Fintype.card V:ℝ) ≠ 0 := by positivity
  simp only [translate,sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,mul_inv_cancel₀ hn,one_smul,sub_self]

theorem centered_distance [Nonempty V] (X : V → Block ℝ d 1) (u : V) :
    ∑ v, energy (X u-X v) =
      (Fintype.card V : ℝ)*energy (translate X u)+∑ v, energy (translate X v) := by
  have hp : (∑ v, pair (translate X u) (translate X v)) = 0 := by
    rw [← pair_sum,translate_zero]
    simp [pair]
  simp_rw [← translate_diff X,energy_diff]
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,hp,mul_zero,sub_zero,
    sum_const,card_univ,nsmul_eq_mul]

theorem distance_total (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ) (u : V) :
    (Fintype.card V:ℝ) - 1 ≤ ∑ v, energy (X u-X v) ∧
    (∑ v, energy (X u-X v)) ≤ (Fintype.card V:ℝ) - 1 +
      (Fintype.card V:ℝ)*(Φ^2-1) := by
  have he : (∑ v, energy (X u-X v)) =
      ∑ v ∈ univ.erase u, energy (X u-X v) := by
    rw [← add_sum_erase univ (fun v => energy (X u-X v)) (mem_univ u),
      sub_self,(energy_zero _).mpr rfl,zero_add]
  have hc : ((univ.erase u).card:ℝ) = (Fintype.card V:ℝ)-1 := by
    exact eq_sub_of_add_eq (by exact_mod_cast card_erase_add_one (mem_univ u))
  rw [he]
  constructor
  · refine le_trans ?_ (sum_le_sum (s:=univ.erase u) fun v hv =>
      (hx u v (Ne.symm (mem_erase.mp hv).1)).1)
    rw [sum_const,nsmul_eq_mul,hc,mul_one]
  refine (sum_le_sum (s:=univ.erase u) fun v hv => (hx u v (Ne.symm (mem_erase.mp hv).1)).2).trans ?_
  rw [sum_const,nsmul_eq_mul,hc]
  nlinarith [sq_nonneg (Φ-1)]

end BoundaryDomains.Bounds.Local
