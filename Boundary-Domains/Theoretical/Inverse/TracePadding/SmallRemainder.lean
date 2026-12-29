import Theoretical.Inverse.TracePadding.SumByCounts

/-! # A uniform error bound for bounded scalar tests -/

noncomputable section
namespace BoundaryDomains.Program

open Finset Filter Topology Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} {d k m n : ℕ} {F : Coeff}
variable {A : Square d} {B : Square m} {Y : Square n}

theorem total_abs (A : Square d) {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t, 0 ≤ t → |f t| ≤ M) :
    |singularTotal A f| ≤ d*M := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun i _ => hf _ (Real.sqrt_nonneg (squaredValues A i)))).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem padded_difference (hd : 0 < d) (hn : 0 < n) (he : d*k + m=n)
    (hc : ∀ t, 0 ≤ t → badCount Y t = badCount A t * k + badCount B t)
    {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t, 0 ≤ t → |f t| ≤ M) :
    |singularTotal Y f/n - singularTotal A f/d| ≤ 2*M*((m:ℝ)/n) := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have h : (d:ℝ)*k + m=n := by exact_mod_cast he
  have h₁ : |singularTotal A f/d| ≤ M := by
    rw [abs_div,abs_of_pos hd',div_le_iff₀ hd',mul_comm M]
    exact total_abs _ hf
  have hu : singularTotal Y f/n - singularTotal A f/d =
      (singularTotal B f - (singularTotal A f/d)*m) / n := by
    rw [padded_spectrum he hc]
    field_simp
    rw [← h]
    ring
  rw [hu,abs_div,abs_of_pos hn',← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn'.le
  apply (abs_sub _ _).trans
  rw [abs_mul,Nat.abs_cast]
  linarith [total_abs B hf,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) m)]

end BoundaryDomains.Program
