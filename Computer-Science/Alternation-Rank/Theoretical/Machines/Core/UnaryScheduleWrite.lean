import Theoretical.Machines.Core.UnaryScheduleInput
import Theoretical.Machines.Core.UnaryHornerTM

namespace NPOracle.UnaryScheduleTM

open Turing StateTransition Polynomial

noncomputable section

variable {n : Nat} (P : Fin n → Polynomial Nat) (word : List Bool) (i : Fin n)

def writing (remaining : Nat) (a : Fin n → Nat) : Cfg P :=
  ⟨some (.inr (.inr ⟨i,none⟩)),some false,bank word [] word.length (active P i) remaining a⟩

private def resumeAt (a : Fin n → Nat) : Cfg P :=
  ⟨some (.inr (.inl i.succ)),none,bank word [] word.length false 0 a⟩

private theorem write_one (m : Nat) (a : Fin n → Nat) :
    (machine P).step (writing P word i (m+1) a) =
      some (writing P word i m (Function.update a i (a i+1))) := by
  simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, writing,
    bank, UnaryProductTM.cells, List.replicate_succ]
  congr 2
  funext k
  rcases k with (b | ((b|b) | j))
  · cases b <;> rfl
  · cases b <;> rfl
  · by_cases h : b = active P i
    · subst b; simp [Function.update, bank, UnaryProductTM.cells]
    · simp [Function.update, bank, h]
  · by_cases h : j = i
    · subst j; simp [Function.update, bank, List.replicate_succ]
    · simp [Function.update, bank, h]

private theorem write_end (a : Fin n → Nat) :
    (machine P).step (writing P word i 0 a) = some (resumeAt P word i a) := by
  simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, writing, jump, resumeAt,
    bank, UnaryProductTM.cells]
  congr 2
  funext k
  rcases k with (b | ((b|b) | j))
  · cases b <;> rfl
  · cases b <;> rfl
  · by_cases h : b = active P i
    · subst b; simp [Function.update, bank, UnaryProductTM.cells]
    · simp [Function.update, bank, h]
  · rfl

private theorem transfer (m : Nat) (a : Fin n → Nat) :
    RunsIn P (writing P word i m a)
      (resumeAt P word i (Function.update a i (a i + m))) (m+1) := by
  induction m generalizing a with
  | zero =>
    rw [Nat.add_zero, Function.update_eq_self]
    exact one P (write_end P word i a)
  | succ m ih =>
    have step := follow P (one P (write_one P word i m a)) (ih (Function.update a i (a i+1)))
    rw [Function.update_self, Function.update_idem, show a i + 1 + m = a i + (m+1) by omega,
      Nat.add_comm 1 (m+1)] at step
    exact step

theorem write_count :
    RunsIn P (writing P word i ((P i).eval word.length) (counts P word.length i.val))
      (stage P word i.succ) ((P i).eval word.length + 1) := by
  have h := transfer P word i ((P i).eval word.length) (counts P word.length i.val)
  have untouched : counts P word.length i.val i = 0 := by simp [counts]
  have next : Function.update (counts P word.length i.val) i ((P i).eval word.length) =
      counts P word.length i.succ.val := by
    funext j
    by_cases e : j = i
    · subst j; simp [counts]
    · have diff : j.val ≠ i.val := fun h => e (Fin.ext h)
      rw [Function.update_of_ne e]
      simp only [counts, Fin.val_succ, show j.val < i.val + 1 ↔ j.val < i.val by omega]
  rw [untouched, Nat.zero_add, next] at h
  exact h

end

end NPOracle.UnaryScheduleTM
