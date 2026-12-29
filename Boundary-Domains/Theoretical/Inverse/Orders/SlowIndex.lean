import Statement.Inverse.Programs.ProgramData
import Mathlib.Data.Nat.Find

/-! # Placing a prescribed sequence at all sufficiently large orders -/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
variable {V : Type*} {d m k : ℕ} {F : Coeff}

theorem slow_index (a : ℕ → ℕ) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      (∀ n, j n * a (j n) ≤ n) ∧
      Tendsto (fun n => (a (j n):ℝ)/n) atTop (𝓝 0) := by
  let j (n : ℕ) := Nat.findGreatest (fun b => b * a b ≤ n) n
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (b*a b)] with n hn ha
    exact Nat.le_findGreatest hn ha
  have hi (n : ℕ) : j n * a (j n) ≤ n :=
    Nat.findGreatest_spec (P:=fun b => b*a b ≤ n) (Nat.zero_le n) (by simp)
  refine ⟨j,hj,hi,?_⟩
  have hu : Tendsto (fun n => (1:ℝ) / j n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hj)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_gt_atTop 0, hj.eventually (eventually_gt_atTop 0)]
      with n hn h
    have hj' : 0 < j n := h
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hi n

theorem slow_repetition (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ j b r : ℕ → ℕ, Tendsto j atTop atTop ∧ Tendsto b atTop atTop ∧
      (∀ n, a (j n)*b n + r n = n ∧ r n < a (j n)) ∧
      Tendsto (fun n => (a (j n):ℝ)/n) atTop (𝓝 0) ∧
      Tendsto (fun n => (r n:ℝ)/n) atTop (𝓝 0) := by
  obtain ⟨j,hj,hi,hu⟩ := slow_index a
  let b (n : ℕ) := n / a (j n)
  let r (n : ℕ) := n % a (j n)
  have hr (n : ℕ) : r n < a (j n) := Nat.mod_lt _ (ha _)
  refine ⟨j,b,r,hj,?_,fun n => ⟨Nat.div_add_mod _ _,hr n⟩,hu,?_⟩
  · exact tendsto_atTop_mono (fun n => (Nat.le_div_iff_mul_le (ha _)).mpr (hi n)) hj
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => by dsimp; positivity) (fun n =>
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr n).le) (Nat.cast_nonneg _))

end BoundaryDomains.Program
