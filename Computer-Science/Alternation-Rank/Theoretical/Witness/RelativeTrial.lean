import Theoretical.Witness.RelativeTrialModel
import Theoretical.Witness.RelativeCapacity
import Theoretical.Witness.RelativeCompiler
import Theoretical.Witness.OrderedLayer

namespace NPOracle.OracleDiagonal.Relative

open WitnessBatchPlan

namespace Trial

variable (A : Trial) (q : Nat)

theorem success_local :
    LengthLocal (max (A.clock.eval q) (6*q+1)) (A.success q) := by
  intro O P h
  have e := orderedLayerLabel_local q O P (fun w hw => h w (hw.trans (le_max_right _ _)))
  have u := run_local A.step (A.clock.eval q) (A.clock.eval q) 1
  unfold success
  apply Finset.sum_congr rfl
  intro t _
  simp only [e,u (A.start (List.replicate q true) (List.ofFn t)) O P (fun w hw => h w (hw.trans (le_max_left _ _)))]

theorem fails (bg : Oracle) (big : 48 * (A.clock.eval q * A.clock.eval q +
    A.clock.eval q + 1) ≤ 2^q) :
    ∃ (i : Fin ((2^q-1)+1)) (z : Marks q),
      A.success q (patched q bg (OrderedWitness.active i) z) < 2/3 := by
  let s := A.clock.eval q
  have plans (t : A.Tape q) :
      Fits q bg 1 s (s*s+s) (fun O => run A.step s O s 1
        (A.start (List.replicate q true) (List.ofFn t))) := by
    simpa only [one_mul] using compile q bg s A.step s
      (A.start (List.replicate q true) (List.ofFn t)) (r := 1) (m := s) (by simp)
  choose P hP using plans
  by_contra! ok
  have hp (i : Fin ((2^q-1)+1)) :
      (2/3 : ℝ) ≤ ∑ t, uniformPrior _ t * ∑ z, uniformPrior _ z *
        correctness OrderedWitness.active (P t) z i := by
    let _ : Nonempty (Marks q) := ⟨fun _ => ⟨0,Nat.two_pow_pos _⟩⟩
    have avg (z : Marks q) : (2/3 : ℝ) ≤ ∑ t, uniformPrior _ t *
        correctness OrderedWitness.active (P t) z i := by
      refine (ok i z).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
      unfold correctness
      rw [(hP t _ z).1]
      simp only [patched,orderedLayerLabel_installed,s]
    calc
      _ = ∑ z : Marks q, uniformPrior _ z * (2/3 : ℝ) := by
        rw [← Finset.sum_mul,uniformPrior_total,one_mul]
      _ ≤ ∑ z : Marks q, uniformPrior _ z * (∑ t, uniformPrior _ t *
          correctness OrderedWitness.active (P t) z i) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (avg z) (uniformPrior_nonneg _)
      _ = _ := by
        simp only [Finset.mul_sum,mul_left_comm]
        exact Finset.sum_comm
  have lim := hidden_batch_capacity (uniformPrior (A.Tape q)) uniformPrior_nonneg
    (uniformPrior_total _) (Nat.two_pow_pos (4*q)) OrderedWitness.active
    (fun he _ hi => hi.trans_le he) (fun e => e.isLt) P (s*s+s)
    (fun i t z => (hP t (OrderedWitness.active i) z).2) (2/3) hp
  exact (sparse big).not_ge lim

end Trial

noncomputable def family (seq : Nat → Trial) : TrialFamily where
  clock m q := max ((seq m).clock.eval q) (6*q+1)
  score m := (seq m).success
  local_score m := (seq m).success_local

/-- The oracle defeats every machine infinitely often. Coin lengths and
verifier code can vary across the enumeration. -/
theorem defeat (seq : Nat → Trial) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (seq m).success q O < 2/3 := by
  apply length_local_diagonal (family := family seq)
  intro m floor bg
  obtain ⟨q,hq,big⟩ := fresh (seq m).clock floor
  obtain ⟨i,z,h⟩ := (seq m).fails q bg big
  exact ⟨q,hq,_,install_preserves_prefix hq bg _,h⟩

end NPOracle.OracleDiagonal.Relative
