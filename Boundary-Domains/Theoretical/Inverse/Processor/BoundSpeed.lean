import Statement.Inverse.Processor.SignalData

/-! # One uniform pace for every word the control can print -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable [Fintype Q] [Fintype V] [DecidableEq K]

theorem pace_le (a : Q × Bool → Op V) : 8 ≤ pace a := Nat.le_add_right _ _

theorem pace_bounds (C : Machine Q K) (a : Q × Bool → Op V) : Tallies (schedule C a) (pace a) := by
  refine ⟨pace_le a,?_⟩
  intro t
  have h := single_le_sum (f:=fun b => (a b).burden) (fun _ _ => Nat.zero_le _)
    (mem_univ (C.line t))
  unfold Op.burden at h
  unfold pace schedule Op.burden
  refine ⟨by omega,by omega,fun i => ?_⟩
  have hv := single_le_sum (f:=fun j => expense ((a (C.line t)).change j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

variable [Fintype K] [DecidableEq Q]

theorem speed_le (C : Machine Q K) (a : Q × Bool → Op V) : 64 ≤ (speed C a:ℝ) := by
  exact_mod_cast (Nat.le_add_right 64 _ : 64 ≤ speed C a)

end BoundaryDomains.Controller
