import Theoretical.Machines.SAT.SATExhaustiveTM

namespace NPOracle.SATExhaustiveTM

open Turing StateTransition

noncomputable section

def exponentOffset : Nat :=
  1000 + clearSlots.length*(900*StackRunSize.machineBound SATWitnessVerificationTM.machine+2)

private theorem length_pow (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem bound_numeric (L slots cells : Nat) :
    let check := 32*(3*L+5)^2+6*L+5
    let cycle := 10*L+check+(slots*(L+check*cells+1)+1)+20
    2*L+3+2^L*cycle ≤ 2^(3*L+(1000+slots*(900*cells+2))) := by
  let check := 32*(3*L+5)^2+6*L+5
  let cycle := 10*L+check+(slots*(L+check*cells+1)+1)+20
  let box := (L+1)^2
  let offset := 1000+slots*(900*cells+2)
  have wide : L+1 ≤ box := by
    change L+1 ≤ (L+1)^2
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have one : 1 ≤ box := by omega
  have quad : 32*(3*L+5)^2 ≤ 800*box := by
    have h := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega : 3*L+5 ≤ 5*(L+1)) 2)
    simp only [mul_pow,← Nat.mul_assoc] at h
    exact h
  have checkBudget : check ≤ 900*box := by
    unfold check
    omega
  have cellsBudget : L+check*cells+1 ≤ (900*cells+2)*box := by
    calc
      _ ≤ box + (900*box)*cells + box :=
        Nat.add_le_add (Nat.add_le_add (by omega) (Nat.mul_le_mul_right cells checkBudget)) one
      _ = _ := by ring
  have loopBudget : 3*box+cycle ≤ offset*box := by
    have clear := Nat.mul_le_mul_left slots cellsBudget
    have bound : 3*box+(10*L+check+(slots*(L+check*cells+1)+1)+20) ≤
        1000*box+slots*((900*cells+2)*box) := by omega
    exact bound.trans_eq (by simp only [offset]; ring)
  have setup : 2*L+3 ≤ 2^L*(3*box) := by
    calc
      _ ≤ 3*box := by omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  calc
    2*L+3+2^L*cycle ≤ 2^L*(3*box+cycle) := (Nat.add_le_add_right setup _).trans_eq (Nat.mul_add _ _ _).symm
    _ ≤ 2^L*(offset*box) := Nat.mul_le_mul_left _ loopBudget
    _ ≤ 2^L*(2^offset*(2^L)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.le_succ _).trans (length_pow offset))
        (Nat.pow_le_pow_left (length_pow L) 2))
    _ = 2^(3*L+offset) := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega

theorem timeBound_le_exponential (L : Nat) : timeBound L ≤ 2^(3*L+exponentOffset) :=
  bound_numeric L clearSlots.length (StackRunSize.machineBound SATWitnessVerificationTM.machine)

/-- A single standard finite machine decides raw SAT in exponential
time, with all work per witness included in the stated clock. -/
theorem run_exponential (word : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine word)
        (some c) (2^(3*word.length+exponentOffset))) ∧
      c.l = none ∧ c.stk .answer = [SATQueryCertificate.decideWord word] := by
  obtain ⟨c,⟨run⟩,halt,out⟩ := run_decideWord word
  exact ⟨c,⟨⟨run.toEvalsTo,run.steps_le_m.trans (timeBound_le_exponential word.length)⟩⟩,halt,out⟩

end

end NPOracle.SATExhaustiveTM
