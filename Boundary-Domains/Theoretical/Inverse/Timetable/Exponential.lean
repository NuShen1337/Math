import Theoretical.Inverse.Processor.BoundSpeed
import Theoretical.Inverse.Counter.MeteredStep

/-! # Absorbing the tests in a segment into the fixed discount base -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

theorem times64 (t : ℕ) : 64^(t+1)+(1:ℝ) ≤ 65^(t+1) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ _ (t+1),pow_succ 65 (t+1)]
    linarith only [ih,show (0:ℝ) ≤ 64^(t+1) by positivity]

theorem absorb (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 0 ≤ x) (hc : a*65*b^2 ≤ c) (t : ℕ) :
    (64^(t+1)+1)*(b^(t+2)*(a*x)) ≤ c^(t+1)*x := by
  have hp : 0 ≤ a := zero_le_one.trans ha
  have hq : 0 ≤ b := zero_le_one.trans hb
  have h₁ := pow_le_pow_right₀ hb (show t+2 ≤ 2*(t+1) by omega)
  rw [pow_mul] at h₁
  have h₂ : a ≤ a^(t+1) := by simpa only [pow_one] using
    (pow_le_pow_right₀ ha (show 1 ≤ t+1 by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hc (t+1)) hx)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ 65^(t+1)*((b^2)^(t+1)*(a^(t+1)*x)) := by gcongr; exact times64 _
    _ = _ := by ring

variable [Fintype Q] [Fintype K] [Fintype V] [DecidableEq Q] [DecidableEq K]

theorem scale_absorb (C : Machine Q K) (a : Q × Bool → Op V) (ht : 0 ≤ x) (t : ℕ) :
    (64^(t+1)+1)*((pace a:ℝ)^(t+2)*(4*sizeCode C (decoder a) none*x)) ≤
      (speed C a:ℝ)^(t+1)*x := by
  apply absorb _ _ ht
  · rw [speed]
    push_cast
    linarith
  · have he : 1 ≤ (sizeCode C (decoder a) none:ℝ) := by
      exact_mod_cast allowance_one (engine C a).step
    linarith
  · have he : 8 ≤ (pace a:ℝ) := by exact_mod_cast pace_le a
    linarith

end BoundaryDomains.Controller
