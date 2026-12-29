import Theoretical.Inverse.RationalAnswers.StartReal
import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Foundations.Coefficients.ColumnSupport
import Theoretical.Foundations.Costs.OptimalCut

/-! # Doubling a low-rank correction preserves its normalized cost -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {V J : Type*} {s t : ℝ}

theorem realify_all_rank (A : Square d) :
    (realify A).rank = A.rank * 2 := by
  obtain ⟨P,B,hp,_,_,ha,hb,hr⟩ := Factor.range_matrix (F:=.complex) (A:=A)
    (by simp [Coeff.admits])
  rw [← hr,← realify_rank hp]
  apply le_antisymm
  · calc
      _ = (realify P * realify A).rank := by rw [← realify_mul,ha]
      _ ≤ _ := rank_mul_le_left _ _
  calc
    _ = (realify A * realify B).rank := by rw [← realify_mul,hb]
    _ ≤ _ := rank_mul_le_left _ _

theorem doubled_eval (X : Table V d) (e : Expr V) :
    eval (fun v => realify (X v)) e = realify (eval X e) := by
  induction e with
  | var => rfl
  | const q =>
    have h (k : ℕ) : (q:ℂ) • (1:Square k) = (q:ℝ) • (1:Square k) := by
      ext i j
      simp [Complex.real_smul]
    rw [eval,eval,h,h,map_smul,Payment.double_one]
  | add _ _ h₁ h₂ => rw [eval,eval,h₁,h₂,map_add]
  | mul _ _ h₁ h₂ => rw [eval,eval,h₁,h₂,realify_mul]
  | adj _ h => rw [eval,eval,h,realify_star]

theorem doubled_correction {A : Square d} {B : Square (d+d)} (hs : 0 ≤ s)
    (h : ‖B-realify A‖ < t-s) : badCount B t ≤ badCount A s * 2 := by
  obtain ⟨X,hx,hr⟩ := spectral_cut A hs
  refine (badCount_le_rank (B:=realify X) ?_).trans ((realify_all_rank X).le.trans
    (Nat.mul_le_mul_right 2 hr))
  have hn := (contractive realify realify_mul realify_star (A-X)).trans hx
  rw [map_sub] at hn
  have ht := dist_triangle B (realify A) (realify X)
  simp only [dist_eq_norm] at ht
  linarith

end BoundaryDomains.Program
