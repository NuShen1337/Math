import Theoretical.Witness.RandomCutSamplingModel
import Paper.FairSampling
import Paper.RandomizedMonotone
import Theoretical.Witness.WitnessProbability
import Theoretical.Machines.Core.FiniteSums
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace NPOracle.RandomCutSampling

open FairSampling

variable {d r b : Nat} (e : Transcript b ≃ Fin d ⊕ Fin r) (t : Nat)

private def tapeEquiv : Transcript (t*b) ≃ Tape d r t :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => e))

private theorem fiber (a : Option (Fin d)) :
    eventCount _ (fun x => attempt e t x = a) = Nat.card {u : Tape d r t // first u = a} := by
  rw [eventCount_card]
  exact Nat.card_congr ((tapeEquiv e t).subtypeEquivOfSubtype (p := fun u => first u = a))

theorem failure (size : d+r = 2^b) (half : 2*r ≤ 2^b) :
    prob (fun x => attempt e t x = none) ≤ (1/2 : ℝ)^t := by
  rw [prob,fiber,Fintype.card_congr (tapeEquiv e t),← Nat.card_eq_fintype_card]
  exact failure_probability_half _ _ _ _ size half

theorem uniform (i j : Fin d) :
    prob (fun x => attempt e t x = some i) = prob (fun x => attempt e t x = some j) := by
  rw [prob,prob,fiber,fiber,uniform_among_acceptances i j]

private theorem sum_event {X : Type} [Fintype X] (p : X → Prop) :
    (∑ x, indicator (p x) 1) = eventCount X p := by
  classical
  unfold eventCount indicator
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

private theorem split (z : Fin d) (p : Fin d → Prop) :
    eventCount _ (fun x => p (sample e z t x)) =
      eventCount _ (fun x => attempt e t x = none) * indicator (p z) 1 +
      eventCount _ (fun x => attempt e t x = some z) * eventCount _ p := by
  classical
  have eq (x : Transcript (t*b)) : indicator (p (sample e z t x)) 1 =
      indicator (attempt e t x = none) 1 * indicator (p z) 1 +
      ∑ i, indicator (attempt e t x = some i) 1 * indicator (p i) 1 := by
    unfold sample
    cases h : attempt e t x with
    | none => simp [indicator]
    | some i =>
      rw [Finset.sum_eq_single i]
      · simp [indicator]
      · intro j _ ne
        simp [indicator,Ne.symm ne]
      · simp
  rw [← sum_event,Finset.sum_congr rfl (fun x _ => eq x),Finset.sum_add_distrib,
    ← Finset.sum_mul,sum_event,Finset.sum_comm,← sum_event p,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul,sum_event,fiber,fiber,uniform_among_acceptances i z]

theorem mixture (z : Fin d) (p : Fin d → Prop) :
    prob (fun x => p (sample e z t x)) =
      prob (fun x => attempt e t x = none) * (indicator (p z) 1 : ℝ) +
      (1 - prob (fun x => attempt e t x = none)) * prob p := by
  have all := split e t z (fun _ => True)
  have full {X : Type} [Fintype X] : eventCount X (fun _ => True) = Fintype.card X :=
    by simp [eventCount]
  rw [full,full,Fintype.card_fin,indicator_true trivial,mul_one] at all
  have mass : (Fintype.card (Transcript (t*b)) : ℝ) =
      eventCount _ (fun x => attempt e t x = none) +
      (eventCount _ (fun x => attempt e t x = some z) : ℝ) * d := by
    exact_mod_cast all
  have hd : (0:ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt z.isLt)
  have ht : (0:ℝ) < Fintype.card (Transcript (t*b)) := by exact_mod_cast Fintype.card_pos
  unfold prob
  rw [split,Fintype.card_fin]
  push_cast
  field_simp
  nlinarith only [congrArg (fun v : ℝ => v * eventCount _ p) mass]

theorem distribution_error (z : Fin d) (p : Fin d → Prop) :
    |prob (fun x => p (sample e z t x)) - prob p| ≤ prob (fun x => attempt e t x = none) := by
  have hd : (0:ℝ) < Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.zero_lt_of_lt z.isLt
  have low : 0 ≤ prob p := div_nonneg (Nat.cast_nonneg _) hd.le
  have high : prob p ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    unfold eventCount
    exact_mod_cast Finset.card_le_univ _
  have hf : 0 ≤ prob (fun x => attempt e t x = none) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [mixture,show ∀ a b c : ℝ, a*b+(1-a)*c-c = a*(b-c) by intros; ring,
    abs_mul,abs_of_nonneg hf]
  refine mul_le_of_le_one_right hf (abs_le.mpr ?_)
  unfold indicator
  split <;> push_cast <;> constructor <;> linarith

theorem fair_plans {n a m draws wins : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    (hd : 0 < draws) (h : ExactMonotoneSuccess G g a m draws wins) (blocks : Nat) :
    ∃ bits, 2^bits ≤ 2*draws ∧
      ∃ plans : Transcript (blocks*bits) → SystemBatchPlan G a m, ∀ s,
        |prob (fun x => (plans x).eval s = g (run s.table)) - (wins:ℝ)/draws| ≤
          (1/2:ℝ)^blocks := by
  obtain ⟨b,r,⟨e⟩,size,half⟩ := bounded_fair_blocks draws hd
  obtain ⟨plans,correct⟩ := h.1
  let z : Fin draws := ⟨0,hd⟩
  refine ⟨b,by omega,fun x => plans (sample e z blocks x),fun s => ?_⟩
  let p := fun i => (plans i).eval s = g (run s.table)
  have hp : prob p = (wins:ℝ)/draws := by
    rw [prob,Fintype.card_fin,← sum_event,← total_eq_sum]
    exact congrArg (fun k : Nat => (k:ℝ)/draws) (correct s)
  rw [← hp]
  exact (distribution_error e blocks z p).trans (failure e blocks size half)

theorem arbitrary_precision {n a m draws wins : Nat} {G : SignedDAG n}
    {g : Transcript n → Bool} (hd : 0 < draws) (h : ExactMonotoneSuccess G g a m draws wins)
    {ε : ℝ} (he : 0 < ε) :
    ∃ width, ∃ plans : Transcript width → SystemBatchPlan G a m, ∀ s,
      |prob (fun x => (plans x).eval s = g (run s.table)) - (wins:ℝ)/draws| < ε := by
  obtain ⟨blocks,hb⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨bits,_,plans,hp⟩ := fair_plans hd h blocks
  exact ⟨_,plans,fun s => lt_of_le_of_lt (hp s) hb⟩

theorem q2 {n a : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    (ha : IsRank G g (topSystem n) a) (rounds calls : Nat) {ε : ℝ} (he : 0 < ε) :
    let K := min a (balancedCapacity rounds calls - 1)
    let target : ℝ := if a = 0 then 1 else if (a-K)%2 = 0 then
      ((a-(a-K)/2 : Nat) : ℝ)/a else ((a+1-(a-K+1)/2 : Nat) : ℝ)/(a+1)
    ∃ width, ∃ plans : Transcript width → SystemBatchPlan G rounds calls, ∀ s,
      |prob (fun x => (plans x).eval s = g (run s.table)) - target| < ε := by
  have h := exact_randomized_monotone ha rounds calls
  dsimp only at h ⊢
  split at h
  · rename_i hz
    rw [ite_eq_left hz]
    simpa using arbitrary_precision (by decide) h he
  · rename_i hn
    rw [ite_eq_right hn]
    split at h
    · rename_i even
      rw [ite_eq_left even]
      exact arbitrary_precision (by omega) h he
    · rename_i odd
      rw [ite_eq_right odd]
      simpa only [Nat.cast_add,Nat.cast_one] using arbitrary_precision (by omega) h he

end NPOracle.RandomCutSampling
