module

public import Statement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Paper

open NuSeal
open scoped BigOperators

private theorem ind_nonneg (b : Bool) : 0 ≤ indicator b := by cases b <;> simp [indicator]

private theorem occurs {k : Nat} (f : Fin k → Bool) (i : Fin k) (yes : f i = true) :
    1 ≤ ∑ j, indicator (f j) := by
  have one := Finset.single_le_sum (fun j _ => ind_nonneg (f j)) (Finset.mem_univ i)
  simpa [yes, indicator] using one

private theorem mass_sum {Ω : Type} [Fintype Ω] {k : Nat} (w : Ω → ℝ)
    (f : Fin k → Ω → Bool) :
    (∑ ω, w ω * ∑ i, indicator (f i ω)) = ∑ i, mass w (f i) := by
  simp only [mass, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem _root_.Solution.cca_loss : CcaLoss := by
  intro Ω _ Q D w real ideal hit fail guess δ f g fresh gap hw half events badRow badTag small test
  have point (ω : Ω) :
      |indicator (real ω) - indicator (ideal ω)| ≤
      indicator (hit ω) + (∑ i, indicator (fail i ω)) + ∑ i, indicator (guess i ω) := by
    have h0 := ind_nonneg (hit ω)
    have r0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => ind_nonneg (fail i ω))
    have t0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => ind_nonneg (guess i ω))
    by_cases eq : real ω = ideal ω
    · rw [eq, sub_self, abs_zero]
      linarith
    · have size : |indicator (real ω) - indicator (ideal ω)| ≤ 1 := by
        cases real ω <;> cases ideal ω <;> simp [indicator]
      apply size.trans
      rcases events ω eq with h | ⟨i, h⟩ | ⟨i, h⟩
      · simp [h, indicator] at *
        linarith
      · linarith [occurs (fun j => fail j ω) i h]
      · linarith [occurs (fun j => guess j ω) i h]
  have diff : mass w real - mass w ideal =
      ∑ ω, w ω * (indicator (real ω) - indicator (ideal ω)) := by
    simp [mass, mul_sub, Finset.sum_sub_distrib]
  have coupling : |mass w real - mass w ideal| ≤
      mass w hit + (∑ i, mass w (fail i)) + ∑ i, mass w (guess i) := by
    rw [diff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ ω, w ω * (indicator (hit ω) + (∑ i, indicator (fail i ω)) +
          ∑ i, indicator (guess i ω)) := by
        apply Finset.sum_le_sum
        intro ω _
        rw [abs_mul, abs_of_nonneg (hw ω)]
        exact mul_le_mul_of_nonneg_left (point ω) (hw ω)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, mass_sum, mass]
  have row := Finset.sum_le_sum (s := Finset.univ) (fun i _ => badRow i)
  have tags := Finset.sum_le_sum (s := Finset.univ) (fun i _ => badTag i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at row tags
  rw [← half]
  linarith [le_abs_self (mass w hit - fresh)]

theorem sum_indicator_mem {A : Type} [Fintype A] [DecidableEq A] (s : Finset A) :
    (∑ a, indicator (decide (a ∈ s))) = (s.card : ℝ) := by
  simp [indicator]

theorem _root_.Solution.independent_list_count : IndependentListCount := by
  intro Ω Seed _ _ _ _ w seeds Q hw total count
  calc
    _ = ∑ ω, (w ω / Fintype.card Seed) * ((seeds ω).card : ℝ) := by
      simp_rw [← Finset.mul_sum, sum_indicator_mem]
    _ ≤ ∑ ω, (w ω / Fintype.card Seed) * Q := Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast count ω) (div_nonneg (hw ω) (by positivity))
    _ = _ := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← Finset.sum_mul, total]; ring

theorem _root_.Solution.profile_comparison : ProfileComparison := by
  intro eps eta hash kappa cpa dlwe column syndrome key batch
  constructor <;> linarith

theorem _root_.Solution.profile_tail : ProfileTail := by
  unfold ProfileTail
  decide

end Paper
