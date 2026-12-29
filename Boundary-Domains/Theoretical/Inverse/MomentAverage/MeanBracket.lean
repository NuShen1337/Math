import Theoretical.Inverse.MomentAverage.MeanOrder

/-! # Bracketing the average of each projection between consecutive grid points -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open BoundaryDomains.Moment
open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

omit [StarOrderedRing R] in
theorem TraceGrid.mean_level [NeZero n] (D : TraceGrid τ n)
    (h : ∀ i, W * D.piece i * star W = D.piece (i+1)) (k : ℕ) (hk : k ≤ n) :
    orbit n (D.level k) W = (k/(n:ℝ)) • (1:R) := by
  rw [orbit_real,D.level_sum h k hk,smul_smul,mul_comm,div_eq_mul_inv]

theorem TraceGrid.trap [NeZero n] (D : TraceGrid τ n) (F : FiniteFactor τ)
    (h : ∀ i, W * D.piece i * star W = D.piece (i+1)) (hp : IsStarProjection P)
    (hc : ∀ i ≤ n, P ≤ D.level i ∨ D.level i ≤ P) :
    ∃ t : ℝ, t • (1:R) ≤ orbit n P W ∧ orbit n P W ≤ (t+1/(n:ℝ)) • (1:R) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let a := (τ P).re
  have ha : 0 ≤ a := F.trace_nonneg hp.nonneg
  have hu : a ≤ 1 := F.proj_trace_le hp
  let k := ⌊a*n⌋₊
  have he : a*(n:ℝ) ≤ n := by nlinarith
  have hk : k ≤ n := Nat.floor_le_of_le he
  have hl : (k:ℝ) ≤ a*n := Nat.floor_le (by positivity)
  have hr : a*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h1 : D.level k ≤ P :=
    F.trace_order (D.projection _ hk) hp (hc _ hk).symm
      (by rw [D.size _ hk]; exact (div_le_iff₀ hn).mpr hl)
  let j := min n (k+1)
  have hj : j ≤ n := min_le_left _ _
  have h2 : P ≤ D.level j := by
    apply F.trace_order hp (D.projection _ hj) (hc _ hj)
    rw [D.size _ hj]
    apply (le_div_iff₀ hn).mpr
    rw [show j = min n (k+1) from rfl,Nat.cast_min,Nat.cast_add,Nat.cast_one]
    exact le_min he hr.le
  refine ⟨k/(n:ℝ),?_,?_⟩
  · simpa only [D.mean_level h k hk] using orbit_mono n W h1
  have g := orbit_mono n W h2
  rw [D.mean_level h j hj] at g
  refine g.trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast (show j ≤ k+1 from min_le_right _ _)

end BoundaryDomains.Tracial
