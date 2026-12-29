import Theoretical.Inverse.Counter.PayTrigger

/-! # Propagation of the state and all dyadic counters -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable [DecidableEq Q] [DecidableEq K] {g h : Panel Q K V → R}
  {C : Machine Q K} {T : TableCode Q V J} {v : V}

theorem Accurate.advance (ha : Accurate D x (C.state t) g) (hx : 0 ≤ x)
    (hc : ∀ j, D.rk (value (combine g h) ((panel C T v).step j)) ≤ x) :
    Accurate D (8*x) (C.state (t+1)) h := by
  intro i
  have he := active_rows ha hc (.inl i)
  rw [value_control] at he
  have hg : D.Close (4*x) (h (register i)) (value (combine g h) (command C (C.line t) i)) := he
  cases i with
  | inl q =>
    rw [value_command,C.target_at] at hg
    exact hg.weak (by linarith)
  | inr i =>
    rw [value_gain] at hg
    have hm := hg.trans ((ha (.inr i)).left (scalar (C.gain (C.line t) i)))
    rw [stateValue,← scalar_mul,C.gain_at] at hm
    exact hm.weak (by linarith)

theorem initial_accurate {Z' : ℕ → Panel Q K V → R} (h : Snapshot D (panel C T v) r Z') :
    Accurate D r (C.state 0) (Z' 0) := by
  intro i
  have he := h.first i
  simp only [panel,value_sub] at he
  exact he

end BoundaryDomains.Controller
