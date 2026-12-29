import Theoretical.Inverse.Programs.ProgramEval

/-! # Stability under simultaneous perturbation of matrix and threshold -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {V J : Type*} {d : ℕ} {F : Coeff} {L : J → Expr V}
  {t s : ℝ} {X : Table V d}

theorem moving_threshold {A : ℕ → Square d} {B : Square d} {u : ℕ → ℝ}
    (ha : Tendsto A atTop (𝓝 B)) (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 ≤ u n) :
    ∀ᶠ n in atTop, badCount B 0 ≤ badCount (A n) (u n) := by
  let t := fun n => u n + ‖B - A n‖
  have ht : Tendsto (fun n => t n ^ 2) atTop (𝓝 0) := by
    simpa [t] using (hu.add (tendsto_const_nhds (x := B) |>.sub ha).norm).pow 2
  have hev : ∀ᶠ n in atTop, ∀ i, 0 < squaredValues B i → t n ^ 2 < squaredValues B i := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : 0 < squaredValues B i
    · exact (ht.eventually_lt_const h).mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [hev] with n hn
  have he : badCount B 0 ≤ badCount B (t n) := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h,hn i (by simpa using hv)⟩
  have hc := badCount_add (A n) (B-A n) (hp n) (norm_nonneg (B-A n))
  rw [add_sub_cancel,badCount_zero (le_refl ‖B-A n‖),add_zero] at hc
  exact he.trans hc

theorem moving_numerator [Fintype J] {A : ℕ → Table V d} {u : ℕ → ℝ}
    (ha : Tendsto A atTop (𝓝 X)) (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 ≤ u n) :
    ∀ᶠ n in atTop, numerator L 0 X ≤ numerator L (u n) (A n) := by
  have he : ∀ᶠ n in atTop, ∀ j, badCount (eval X (L j)) 0 ≤
      badCount (eval (A n) (L j)) (u n) := by
    refine eventually_all.mpr fun j => ?_
    exact moving_threshold (((eval_continuous d (L j)).tendsto X).comp ha) hu hp
  exact he.mono fun _ h => Finset.sum_le_sum (fun j _ => h j)

end BoundaryDomains.Program
