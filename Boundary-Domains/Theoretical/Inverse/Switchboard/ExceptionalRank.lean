import Theoretical.Inverse.Switchboard.TerminalSite
import Theoretical.Inverse.Switchboard.ExchangeOutput
import Theoretical.Inverse.Neutral.ClockLower

/-! # The exceptional test costs at most eight ranks -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem Trajectory.exceptional (a : Trajectory p q) (hq : 0 < q) (hp : q ≤ p) (N : ℕ) :
    let E := display (fun i => a.values N (low i) - a.nextValues N i)
    E.rank ≤ 8 ∧ ‖E‖ ≤ a.error N := by
  have ha := (a.decrease hq hp N).1
  constructor
  · refine first_rank _ (fun i hi => ?_)
    by_contra hn
    have he := a.low_error i
    rw [ite_eq_right hn] at he
    exact hi (by exact_mod_cast he)
  · refine display_norm _ ha.le (fun i => ?_)
    rw [Rat.cast_sub,a.low_error]
    split
    · exact (abs_of_pos ha).le
    · simpa using ha.le

theorem Trajectory.assignment (a : Trajectory p q) (hq : 0 < q) (hp : q ≤ p)
    (F : Coeff) (N : ℕ) :
    ∃ X : Input (8*2^N), Feasible F X ∧ numerator (neutral p q) 0 X ≤ 8 ∧
      ∀ j, ‖eval X (neutral p q j)‖ ≤ a.error N := by
  obtain ⟨X,hX,h⟩ := a.output F N
  obtain ⟨hr,he⟩ := a.exceptional hq hp N
  refine ⟨X,hX,?_,fun j => ?_⟩
  · rw [numerator,sum_eq_single (true,true)]
    · simpa only [h,ite_true,badCount_at_zero] using hr
    · intro j _ hj
      rw [h,ite_eq_right hj,badCount_at_zero,rank_zero]
    · simp
  · rw [h]
    split
    · exact he
    · rw [norm_zero]
      exact (a.decrease hq hp N).1.le

theorem Trajectory.cost (a : Trajectory p q) (hq : 0 < q) (hp : q ≤ p)
    (F : Coeff) (N : ℕ) :
    price F (neutral p q) (8*2^N) 0 ≤ (1/2:ℝ)^N ∧
    price F (neutral p q) (8*2^N) (a.error N) = 0 := by
  obtain ⟨X,hX,hc,he⟩ := a.assignment hq hp F N
  have hd : 0 < 8*2^N := by positivity
  refine ⟨(price_le _ 0 hX).trans ?_,(no_charge _ (a.decrease hq hp N).1.le hd).mpr
    ⟨X,hX,he⟩⟩
  push_cast
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (numerator (neutral p q) 0 X : ℝ) ≤ 8 := by exact_mod_cast hc
  simpa using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^N)

end BoundaryDomains.Clock
