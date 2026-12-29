import Paper.Inverse.RateClock.ClockPrice
import Theoretical.Inverse.RateLaw.FirstSignal
import Theoretical.Inverse.RateLaw.PickLevel
import Statement.Inverse.Realization.OrderData
import Paper.Inverse.Assembly.Transfer

/-! # A strict approximation at each depth, with no dependence on the field -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

theorem strict_levels (hh : 0 < h) (hp : 0 < p) (hg : Compiled (list u h p) G q K ρ)
    (hx : WindowTransfer G A l B δ) (F : Coeff) (n : ℕ) :
    Reaches F A.Adj 0 (↑(q+l:ℕ)-1/(radix h:ℝ)^n) (704*(radix h)^n) := by
  have hm := zero_lt_one.trans (radix_large hh)
  obtain ⟨h₀,h₁⟩ := ratio_range u hp
  have hr := h₁.trans (by norm_num : (1:ℚ)/2 ≤ 1)
  have he := (ladder_price .rational hh (degree_pos u hp) h₀.le hr n).1
  have hl := (hg.strictWrite .rational (8*(radix h)^n) (by positivity)).trans he
  rw [Factor.multiplier,show 11*(8*(radix h)^n*8) = 704*(radix h)^n by ring] at hl
  rw [Nat.cast_add,add_sub_right_comm]
  apply hx.build le_rfl hx.radius.le
  apply Reaches.of_rational _ F
  apply (reaches_iff (by positivity) le_rfl).mpr
  linarith

theorem strict_cover (hh : 0 < h) (hp : 0 < p) (hg : Compiled (list u h p) G q K ρ)
    (hx : WindowTransfer G A l B δ) (F : Coeff) (ht : 0 < t) (he : t ≤ 1) :
    ∃ d : ℕ, Reaches F A.Adj 0 (↑(q+l:ℕ)-t) d ∧ (d:ℝ) ≤ 704*radix h/t := by
  obtain ⟨n,hn,hl⟩ := pick_strict (radix_large hh) ht he
  refine ⟨_,(strict_levels hh hp hg hx F n).relax le_rfl (sub_le_sub_left hn _),?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

end BoundaryDomains.Rates
