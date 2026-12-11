import Theoretical.Machines.Core.UnaryScheduleWrite

namespace NPOracle.UnaryScheduleTM

open Turing StateTransition Polynomial

noncomputable section

variable {n : Nat} (P : Fin n → Polynomial Nat) (word : List Bool)

private theorem inj (i : Fin n) : Function.Injective (phase P i).slot :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj h)

private theorem image (i : Fin n) (l : Option (UnaryHornerTM.Label (coeffs P i).length))
    (flag : Bool) (value : Nat) :
    let a := counts P word.length i.val
    let t := bank word [] word.length false 0 a
    StackPhaseLink.image (phase P i) t (UnaryHornerTM.config l flag word.length value 0) =
      (⟨some (.inr (.inr ⟨i,l⟩)),some false,bank word [] word.length flag value a⟩ : Cfg P) := by
  dsimp only
  have same : l.elim (phase P i).stop (phase P i).label = .inr (.inr ⟨i,l⟩) := by cases l <;> rfl
  unfold StackPhaseLink.image
  dsimp only [UnaryHornerTM.config]
  rw [same]
  apply congrArg (TM2.Cfg.mk _ (some false))
  apply StackPhaseLink.place_agrees _ (inj P i)
  · rintro (b|b)
    · cases b <;> rfl
    · rfl
  · rintro (b|(k|j)) no
    · cases b <;> rfl
    · exact False.elim (no ⟨k,rfl⟩)
    · rfl

private theorem cycle (i : Fin n) :
    RunsIn P (stage P word i.castSucc) (stage P word i.succ)
      (1 + (UnaryHornerTM.clockPolynomial (coeffs P i) 0).eval word.length + ((P i).eval word.length + 1)) := by
  let a := counts P word.length i.val
  let t := bank word [] word.length false 0 a
  let beginEval : Cfg P := ⟨some (.inr (.inr ⟨i,some (.enter 0 false)⟩)),some false,t⟩
  have enter : (machine P).step (stage P word i.castSucc) = some beginEval := by
    simp only [machine, FinTM2.step, TM2.step, stage, instructions, Fin.val_castSucc,
      dite_eq_left i.isLt, TM2.stepAux]
    rfl
  let cs := coeffs P i
  have evalRun := StackPhaseLink.embed_run (phase P i) (inj P i) (fun _ => rfl) t
    (UnaryHornerTM.instructions cs) (instructions P) (fun _ => rfl) (UnaryHornerTM.run_polynomial (P i) word.length)
  have run : RunsIn P beginEval (writing P word i ((P i).eval word.length) a)
      ((UnaryHornerTM.clockPolynomial cs 0).eval word.length) := by
    have initial := image P word i (some (.enter 0 false)) false 0
    have last := image P word i none (active P i) ((P i).eval word.length)
    change StackPhaseLink.image (phase P i) t _ = beginEval at initial
    change StackPhaseLink.image (phase P i) t _ = writing P word i ((P i).eval word.length) a at last
    rw [← initial, ← last]
    exact evalRun
  exact follow P (follow P (one P enter) run) (write_count P word i)

private theorem run_to (j : Nat) (h : j ≤ n) :
    RunsIn P (initList (machine P) word) (stage P word ⟨j,Nat.lt_succ_of_le h⟩) ((work P j).eval word.length) := by
  induction j with
  | zero => exact run_input P word
  | succ j ih =>
    let i : Fin n := ⟨j,h⟩
    rw [work, dite_eq_left (show j < n from h), eval_add, eval_add, eval_add, eval_add, eval_C]
    exact follow P (ih (Nat.le_of_succ_le h)) (cycle P word i)

/-- Compute a finite family of polynomial counters starting with the single
raw input stack. The original word is restored and both accumulators are empty. -/
theorem run_schedule :
    Nonempty (EvalsToInTime (machine P).step (initList (machine P) word) (some (final P word))
      ((timeBound P).eval word.length)) := by
  have full : counts P word.length n = fun i => (P i).eval word.length := by
    funext i; simp only [counts, ite_eq_left i.isLt]
  have stop : (machine P).step (stage P word ⟨n,Nat.lt_succ_self n⟩) = some (final P word) := by
    simp only [machine, FinTM2.step, TM2.step, stage, instructions, dite_eq_right (Nat.lt_irrefl n), TM2.stepAux, full]
    rfl
  rw [timeBound, eval_add, eval_C]
  exact follow P (run_to P word n le_rfl) (one P stop)

end

end NPOracle.UnaryScheduleTM
