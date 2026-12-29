import Theoretical.Inverse.Processor.LastCharge
import Theoretical.Inverse.Timetable.Exponential
import Theoretical.Inverse.Counter.MeteredStep
import Statement.Inverse.Timetable.PayoutData

/-! # Bounds on paid and unpaid entries of a run -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable [Algebra ℂ R] {f : ℕ → Op V} {g : Core → R} {Z' : ℕ → Bus V → R}
  {u : ℕ → ℝ} {T : ℕ → ℕ}

theorem Costs.all_times (h : Costs D f x Z') (hx : 0 ≤ x)
    (hc : Payment.Closed D S) (hr : Repairs D S) (hi : ∀ t i, Z' t i ∈ S)
    (hk : Tallies f k) (hh : Dated f T) (hs : Reads D S f T u) (t : ℕ) :
    D.rk (Z' t none) ≤ stream T u t+(64^(t+1)+1)*((k:ℝ)^(t+2)*x) := by
  obtain ⟨i,j,rfl,hj,_⟩ := inside_segment hh.inc t
  rcases hj.eq_or_lt with rfl | hlt
  · have e := h.payment (a:=u i) hx hc hr hi hk (hh.segment i)
      (by rw [at_end hh.inc]; exact hs i)
    rw [at_end hh.inc,stream_tick hh.inc]
    rwa [at_end hh.inc] at e
  · rw [stream_inside hh.inc _ hlt,zero_add]
    let t := start T i+j
    refine (h.idle ((hh.segment i).live _ hlt)).trans ?_
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from le_trans (by decide) hk.1)
    apply le_trans (look_ahead hk.1 hx t)
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (Nat.le_succ (t+1))) hx)
    exact le_mul_of_one_le_left (by positivity) (by simp)

variable [Fintype Q] [Fintype K] [Fintype V] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {a : Q × Bool → Op V} {Y' : ℕ → Panel Q K (Bus V) → R}

theorem scheduled_bound (h : Snapshot D (engine C a) r Y') (hr : 0 ≤ r)
    (hc : Payment.Closed D S) (hp : Repairs D S) (hi : ∀ t i, Y' t i ∈ S)
    (hh : Dated (schedule C a) T) (hs : Reads D S (schedule C a) T u) (t : ℕ) :
    D.rk (Y' t (engine C a).pay) ≤ stream T u t+(speed C a:ℝ)^(t+1)*r := by
  have hm : Costs D (schedule C a) (4*sizeCode C (decoder a) none*r) (memory Y') :=
    emitted (C:=C) (T:=decoder a) (v:=none) h hr
  exact (hm.all_times (by positivity) hc hp (fun i j => hi i (storeAt j))
    (pace_bounds C a) hh hs t).trans (add_le_add_right (scale_absorb C a hr t) _)

end BoundaryDomains.Controller
