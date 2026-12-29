import Statement.Inverse.Counter.CounterData

/-! # Exact scalar arithmetic for a counter instruction -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

theorem dyad_pos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity

theorem dyad_le (n : ℕ) : dyad n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem dyad_small (hn : n ≠ 0) : dyad n ≤ 1/2 := by
  obtain _|n := n
  · contradiction
  rw [dyad,pow_succ]
  exact mul_le_of_le_one_left (by norm_num) (dyad_le n)

theorem dyad_zero : dyad 0=1 := by rw [dyad,pow_zero]

theorem motion_mul (z : Motion) (n : ℕ) :
    z.factor (bit n) * dyad n = dyad (z.perform n) := by
  cases z with
  | keep => rw [Motion.factor,one_mul,Motion.perform]
  | inc => rw [Motion.factor,Motion.perform,dyad,dyad,pow_succ']
  | dec =>
    cases n with
    | zero => norm_num [Motion.factor,Motion.perform,bit]
    | succ n =>
      simp only [Motion.factor,bit,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,↓reduceIte,Motion.perform,
        Nat.add_sub_cancel,dyad,pow_succ]
      ring

end BoundaryDomains.Controller
