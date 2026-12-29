import Theoretical.Inverse.Division.WeightedCount
import Mathlib.Tactic.NoncommRing

/-! # The cost of commuting a matrix through all cyclic positions -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {U Y : Square d} {t : ℝ}

theorem pow_contraction (hu : ‖U‖ ≤ 1) (j : ℕ) : ‖U^j‖ ≤ 1 := by
  induction j with
  | zero => rw [pow_zero]; exact (projection_one d).norm_le_one
  | succ j ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ih)

theorem crossing_power (f : Square d) (hu : ‖U‖ ≤ 1) (ht : 0 ≤ t) (j : ℕ) :
    badCount (f*U^j - U^j*f) (j*t) ≤ j * badCount (f*U - U*f) t := by
  induction j with
  | zero => simp [badCount_at_zero]
  | succ j ih =>
    have he : f*U^(j+1) - U^(j+1)*f =
        (f*U^j - U^j*f)*U + U^j*(f*U-U*f) := by rw [pow_succ]; noncomm_ring
    have h₁ := badCount_right (f*U^j-U^j*f) hu (by positivity : 0 ≤ (j:ℝ)*t)
    have h₂ := badCount_left (pow_contraction hu j) (f*U-U*f) ht
    rw [mul_one] at h₁
    rw [one_mul] at h₂
    rw [he,Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
    exact (badCount_add _ _ (by positivity : 0 ≤ (j:ℝ)*t) ht).trans
      (Nat.add_le_add (h₁.trans ih) h₂)

theorem pair_sum (m : ℕ) : ∑ j ∈ Finset.range m, j = m.choose 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ n 1,Nat.choose_one_right,add_comm]

theorem orbit_count (f : Square d) (hu : ‖U‖ ≤ 1) (ht : 0 ≤ t) (m : ℕ) :
    badCount (∑ j ∈ Finset.range m, U^j*f*(U^j)ᴴ) (m*t) ≤ m * badCount f t := by
  have h := badCount_sum (Finset.range m) (fun j => U^j*f*(U^j)ᴴ)
    (fun _ => t) (fun _ => ht)
  have hle (j) : badCount (U^j*f*(U^j)ᴴ) t ≤ badCount f t :=
    badCount_contract f (pow_contraction hu j) (by rw [l2_opNorm_conjTranspose]; exact pow_contraction hu j) ht
  simpa using h.trans (Finset.sum_le_sum fun j _ => hle j)

theorem crossing_sum (f : Square d) (hu : ‖U‖ ≤ 1) (hy : ‖Y‖ ≤ 2) (ht : 0 ≤ t) (m : ℕ) :
    badCount (∑ j ∈ Finset.range m, (f*U^j-U^j*f)*Y*(U^j)ᴴ)
      ((m.choose 2 : ℕ)*(t*2)) ≤ m.choose 2 * badCount (f*U-U*f) t := by
  let R := fun j : ℕ => (f*U^j-U^j*f)*Y*(U^j)ᴴ
  have hb (j : ℕ) : badCount (R j) (j*(t*2)) ≤ j*badCount (f*U-U*f) t := by
    have h₁ := badCount_right (f*U^j-U^j*f) hy (by positivity : 0 ≤ (j:ℝ)*t)
    have h₂ := badCount_right ((f*U^j-U^j*f)*Y)
      (show ‖(U^j)ᴴ‖ ≤ 1 by rw [l2_opNorm_conjTranspose]; exact pow_contraction hu j)
      (by positivity : 0 ≤ (j:ℝ)*t*2)
    rw [mul_one] at h₂
    rw [← mul_assoc]
    exact h₂.trans (h₁.trans (crossing_power f hu ht j))
  have h := badCount_sum (Finset.range m) R (fun j => j*(t*2)) (fun j => by positivity)
  have he := h.trans (Finset.sum_le_sum fun j _ => hb j)
  rwa [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,pair_sum] at he

end BoundaryDomains
