import Statement.Foundations.Safe.WindowInputs
import Theoretical.Foundations.Busy.FiniteChoice

/-! # The prescribed window is computable and at most one over four times the size -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem rounded_up_run : Run Zero (fun n : ℕ => Nat.clog 2 (4*n)) := by
  have htest : Computes Zero (fun p : ℕ × ℕ => 4*p.1 ≤ 2^p.2) :=
    ((Run.const 4).nmul Run.fst).nle ((Run.const 2).npow Run.snd)
  exact minimum_run htest (fun _ => Nat.le_pow_clog (by decide) _)
    (fun _ _ h => Nat.clog_le_of_le_pow h)

theorem standard_run : Run Zero standardWindow := by
  exact (Run.const (1/2:ℚ)).qpow rounded_up_run

theorem standard_pos (n : ℕ) : 0 < standardWindow n := by
  unfold standardWindow
  positivity

theorem standard_limit (n : ℕ) : 4*(n:ℝ) * standardWindow n ≤ 1 := by
  have h : (4:ℝ)*n ≤ 2^(Nat.clog 2 (4*n)) := by
    exact_mod_cast Nat.le_pow_clog (show 1 < (2:ℕ) by decide) (4*n)
  unfold standardWindow
  push_cast
  rw [one_div,inv_pow,← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [one_mul])

theorem standard_four (n : ℕ) : 16*(n:ℝ) * standardWindow (4*n) ≤ 1 := by
  have h := standard_limit (4*n)
  push_cast at h
  linarith

end BoundaryDomains.Effective
