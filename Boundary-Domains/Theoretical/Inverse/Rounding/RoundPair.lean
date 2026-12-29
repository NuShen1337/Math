import Theoretical.Inverse.Rounding.Push

/-! # Two rank-one projections on a neighboring pair of coordinates -/

noncomputable section
namespace BoundaryDomains.Rounding

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {A B C D E : Square d} {x y t u : ℝ}

theorem line_rank (d : ℕ) (x y : ℝ) : (line d x y).rank ≤ 1 := by
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (edge d x y))

theorem line_psd (d : ℕ) (x y : ℝ) : (line d x y).PosSemidef := by
  exact posSemidef_self_mul_conjTranspose _

theorem two_lines (d : ℕ) {a b c e : ℝ} (h : a*b+c*e = 0)
    (hx : a^2+c^2 = x) (hy : b^2+e^2 = y) :
    line d a b + line d c e = x • head (d+1) + y • push (d+1) (head d) := by
  rw [push_head]
  have hh : (a:ℂ)*b+c*e = 0 := by exact_mod_cast h
  have hh' : (b:ℂ)*a+e*c = 0 := by rw [mul_comm,mul_comm (e:ℂ)]; exact hh
  have h₁ : (a:ℂ)*a+c*c = x := by rw [← sq,← sq]; exact_mod_cast hx
  have h₂ : (b:ℂ)*b+e*e = y := by rw [← sq,← sq]; exact_mod_cast hy
  ext i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simpa [line,edge,Matrix.mul_apply,head,single_apply,-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one'] using h₁
    by_cases hj' : j = (0 : Fin (d+1)).succ
    · subst j
      simpa [line,edge,Matrix.mul_apply,head,single_apply,-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',zero_ne_next] using hh
    simp [line,edge,Matrix.mul_apply,head,hj,hj',Ne.symm hj,-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one']
  by_cases hi' : i = (0 : Fin (d+1)).succ
  · subst i
    by_cases hj : j = 0
    · subst j
      simpa [line,edge,Matrix.mul_apply,head,single_apply,-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',zero_ne_next] using hh'
    by_cases hj' : j = (0 : Fin (d+1)).succ
    · subst j
      simpa [line,edge,Matrix.mul_apply,head,single_apply,-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',zero_ne_next] using h₂
    simp [line,edge,Matrix.mul_apply,head,hj,hj',Ne.symm hj',-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',zero_ne_next]
  simp [line,edge,Matrix.mul_apply,head,hi,hi',Ne.symm hi,Ne.symm hi',-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one']

theorem other_line (d : ℕ) (hx : x^2 + y^2 = 1) :
    (head (d+1) + push (d+1) (head d) - line d x y).PosSemidef := by
  have h := two_lines (a := x) (b := y) (c := -y) (e := x) (x := 1) (y := 1) d
    (by ring) (by simpa using hx) (by linarith)
  rw [one_smul,one_smul] at h
  rw [← h,add_sub_cancel_left]
  exact line_psd _ _ _

theorem matched_pair (d : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ P Q : Square (d+2), P.PosSemidef ∧ Q.PosSemidef ∧
      (head (d+1) + push (d+1) (head d) - P).PosSemidef ∧
      (head (d+1) + push (d+1) (head d) - Q).PosSemidef ∧
      P.rank ≤ 1 ∧ Q.rank ≤ 1 ∧
      P + Q = (1+t) • head (d+1) + (1-t) • push (d+1) (head d) := by
  let a := Real.sqrt ((1+t)/2)
  let b := Real.sqrt ((1-t)/2)
  have ha : a^2 = (1+t)/2 := Real.sq_sqrt (by linarith)
  have hb : b^2 = (1-t)/2 := Real.sq_sqrt (by linarith)
  refine ⟨line d a b,line d a (-b),line_psd _ _ _,line_psd _ _ _,
    other_line d (by linarith),other_line d (by nlinarith),
    line_rank _ _ _,line_rank _ _ _,?_⟩
  exact two_lines _ (by ring) (by linarith) (by nlinarith)

end BoundaryDomains.Rounding
