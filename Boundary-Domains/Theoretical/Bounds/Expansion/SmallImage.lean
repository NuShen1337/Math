import Statement.Bounds.Sparse.Graph
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fintype

/-! # A geometric bound for the ten-permutation construction -/

noncomputable section
namespace BoundaryDomains.Bounds.Expanders

open Finset Equiv
open scoped Classical

variable {a b s t n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem choose_ratio (hs : 5*s ≤ 3*a) (b : ℕ) :
    (s.choose b : ℝ) ≤ (3/5:ℝ)^b * a.choose b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hm (n : ℕ) : (n.choose (b+1):ℝ) * (↑(b+1 : ℕ) : ℝ) =
        n.choose b * (↑(n-b : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n b
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (↑(b+1 : ℕ) : ℝ) from by positivity)
    rw [hm,mul_assoc,hm,pow_succ]
    have h : (↑(s-b : ℕ) : ℝ) ≤ 3/5 * (↑(a-b : ℕ) : ℝ) := by
      have hx : (5:ℝ) * (↑(s-b : ℕ) : ℝ) ≤ 3 * (↑(a-b : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 5*(s-b) ≤ 3*(a-b))
      linarith
    exact (mul_le_mul ih h (by positivity) (by positivity)).trans_eq (by ring)

theorem small_subset (ht : t ≤ b) (hb : 2*b ≤ a) : a.choose t ≤ a.choose b := by
  induction b,ht using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem ten_bound (hb : 2*b ≤ a) (ht : 10*t ≤ b) (hs : s ≤ b+t) :
    (a.choose b:ℝ) * (a.choose t:ℝ) * ((s.choose b:ℝ) / a.choose b)^10 ≤ (1/4:ℝ)^b := by
  let B : ℝ := s.choose b
  let C : ℝ := a.choose b
  have hc : 0 < C := by unfold C; exact_mod_cast Nat.choose_pos (show b ≤ a from by omega)
  have hb' : 0 ≤ B := Nat.cast_nonneg _
  have hr : B / C ≤ (3/5:ℝ)^b := (div_le_iff₀ hc).mpr (choose_ratio (by omega) _)
  have ht' : (a.choose t:ℝ) ≤ C := by unfold C; exact_mod_cast small_subset (show t ≤ b by omega) hb
  have h₂ : B^2 ≤ (8:ℝ)^b := by
    have ho : B ≤ (2:ℝ)^s := by unfold B; exact_mod_cast Nat.choose_le_two_pow s b
    refine (pow_le_pow_left₀ hb' ho 2).trans ?_
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ C*C*(B/C)^10 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht' hc.le) (by positivity)
    _ = B^2 * (B/C)^8 := by field_simp
    _ ≤ 8^b * ((3/5:ℝ)^b)^8 := mul_le_mul h₂
      (pow_le_pow_left₀ (by positivity) hr 8) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,Nat.mul_comm b 8,pow_mul,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

end BoundaryDomains.Bounds.Expanders
