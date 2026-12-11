import Theoretical.Machines.Core.StackMachineSpace
import Mathlib.Tactic.Linarith

namespace NPOracle.TimedStackSimulation

open Turing StateTransition TM2to1

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]

private abbrev SimCfg (Γ : K → Type) (Λ σ : Type) := TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ
private abbrev Columns (Γ : K → Type) := ListBlank (∀ k, Option (Γ k))

private abbrev RunsIn {α : Type} (step : α → Option α) (a b : α) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime step a (some b) n)

private theorem one {α : Type} {step : α → Option α} {a b : α} (h : step a = some b) : RunsIn step a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {α : Type} {step : α → Option α} {a b c : α} {p q : Nat}
    (h : RunsIn step a b p) (k : RunsIn step b c q) : RunsIn step a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q a b (some c) h k⟩

private theorem widen {α : Type} {step : α → Option α} {a b : α} {p q : Nat}
    (h : RunsIn step a b p) (hp : p ≤ q) : RunsIn step a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private abbrev home (columns : Columns Γ) : Tape (Γ' K Γ) := Tape.mk' ∅ (addBottom columns)

private abbrev rightOfHome (columns : Columns Γ) (n : Nat) : Tape (Γ' K Γ) :=
  (Tape.move Dir.right)^[n] (home columns)

private def represents (columns : Columns Γ) (tapes : ∀ k, List (Γ k)) : Prop :=
  ∀ k, columns.map (proj k) = ListBlank.mk ((tapes k).map some).reverse

private theorem go_run (program : Λ → TM2.Stmt Γ Λ σ) {k : K} (act : StAct K Γ σ k)
    (q : TM2.Stmt Γ Λ σ) (r : σ) {stack : List (Γ k)} {columns : Columns Γ}
    (layout : columns.map (proj k) = ListBlank.mk (stack.map some).reverse) (n : Nat) (hn : n ≤ stack.length) :
    RunsIn (TM1.step (tr program)) ⟨some (.go k act q), r, home columns⟩
      ⟨some (.go k act q), r, rightOfHome columns n⟩ n := by
  induction n with
  | zero => exact ⟨EvalsToInTime.refl _ _⟩
  | succ n ih =>
    have next : TM1.step (tr program) ⟨some (.go k act q), r, rightOfHome columns n⟩ =
        some ⟨some (.go k act q), r, rightOfHome columns (n + 1)⟩ := by
      change _ = some (⟨some (.go k act q), r, (Tape.move Dir.right)^[n + 1] (home columns)⟩ : SimCfg Γ Λ σ)
      rw [Function.iterate_succ_apply']
      simp only [TM1.step, TM1.stepAux, tr, Tape.mk'_nth_nat, Tape.move_right_n_head, addBottom_nth_snd]
      rw [stk_nth_val _ layout, List.getElem?_eq_getElem]
      · rfl
      · rw [List.length_reverse]
        omega
    exact thenRun (ih (by omega)) (one next)

private theorem return_run (program : Λ → TM2.Stmt Γ Λ σ) (q : TM2.Stmt Γ Λ σ) (r : σ)
    (columns : Columns Γ) (n : Nat) :
    RunsIn (TM1.step (tr program)) ⟨some (.ret q), r, rightOfHome columns n⟩
      ⟨some (.ret q), r, home columns⟩ n := by
  induction n with
  | zero => exact ⟨EvalsToInTime.refl _ _⟩
  | succ n ih =>
    have next : TM1.step (tr program) ⟨some (.ret q), r, rightOfHome columns (n + 1)⟩ =
        some ⟨some (.ret q), r, rightOfHome columns n⟩ := by
      change TM1.step (tr program) ⟨some (.ret q), r, (Tape.move Dir.right)^[n + 1] (home columns)⟩ = _
      simp only [TM1.step]
      rw [Option.some_inj, tr, TM1.stepAux, Tape.move_right_n_head, Tape.mk'_nth_nat,
        addBottom_nth_succ_fst, TM1.stepAux, Function.iterate_succ', Function.comp_apply, Tape.move_right_left]
      rfl
    simpa only [Nat.add_comm 1 n] using thenRun (one next) ih

private theorem stack_action (program : Λ → TM2.Stmt Γ Λ σ) {k : K} (act : StAct K Γ σ k)
    (q : TM2.Stmt Γ Λ σ) (r : σ) (tapes : ∀ j, List (Γ j)) (columns : Columns Γ) (layout : represents columns tapes) :
    let r' := stVar r (tapes k) act
    let next := stWrite r (tapes k) act
    let updated := Function.update tapes k next
    ∃ columns', represents columns' updated ∧
      RunsIn (TM1.step (tr program))
        (TM1.stepAux (trNormal (stRun act q)) r (home columns))
        (TM1.stepAux (trNormal q) r' (home columns')) ((tapes k).length + next.length + 2) := by
  let pre := (tapes k).length
  let r' := stVar r (tapes k) act
  let postStack := stWrite r (tapes k) act
  let post := postStack.length
  obtain ⟨columns', layout', performs⟩ := tr_respects_aux₂
    (q := (TM1.Stmt.goto fun _ _ => .ret q)) (v := r) layout act
  refine ⟨columns', layout', ?_⟩
  have scan := go_run program act q r (layout k) pre le_rfl
  have action : TM1.step (tr program) ⟨some (.go k act q), r, rightOfHome columns pre⟩ =
      some ⟨some (.ret q), r', rightOfHome columns' post⟩ := by
    change some (TM1.stepAux (tr program (.go k act q)) r (rightOfHome columns pre)) = _
    rw [tr, TM1.stepAux, Tape.move_right_n_head, Tape.mk'_nth_nat, addBottom_nth_snd,
      stk_nth_val _ (layout k), List.getElem?_eq_none (le_of_eq List.length_reverse),
      Option.isNone, cond, performs, TM1.stepAux, Function.update_self]
  have back := return_run program q r' columns' post
  have resume : TM1.step (tr program) ⟨some (.ret q), r', home columns'⟩ =
      some (TM1.stepAux (trNormal q) r' (home columns')) := by
    change some (TM1.stepAux (tr program (.ret q)) r' (home columns')) = _
    rw [tr, TM1.stepAux, Tape.mk'_head, addBottom_head_fst]
    rfl
  rw [trNormal_run]
  exact widen (thenRun scan (thenRun (one action) (thenRun back (one resume)))) (by dsimp only [pre, post, postStack]; omega)

private def statementClock (depth height : Nat) : Nat := depth * (2 * (height + depth) + 2)

private theorem statementClock_mono {a b h i : Nat} (depth : a ≤ b) (height : h ≤ i) :
    statementClock a h ≤ statementClock b i := by
  unfold statementClock
  exact Nat.mul_le_mul depth (by omega)

omit [DecidableEq K] in
private theorem after_write_length {k : K} (act : StAct K Γ σ k) (r : σ) (stack : List (Γ k)) :
    (stWrite r stack act).length ≤ stack.length + 1 := by cases act <;> simp [stWrite, List.length_tail]; omega

private theorem statement_timed (program : Λ → TM2.Stmt Γ Λ σ) (q : TM2.Stmt Γ Λ σ) (r : σ)
    (tapes : ∀ k, List (Γ k)) (columns : Columns Γ) (layout : represents columns tapes)
    (height : Nat) (bounded : ∀ k, (tapes k).length ≤ height) :
    ∃ b, TrCfg (TM2.stepAux q r tapes) b ∧
      RunsIn (TM1.step (tr program)) (TM1.stepAux (trNormal q) r (home columns)) b
        (statementClock (statementDepth q) height) := by
  induction q using stmtStRec generalizing r tapes columns height with
  | run k act q ih =>
    let written := stWrite r (tapes k) act
    let updated := Function.update tapes k written
    let r' := stVar r (tapes k) act
    have newLength : written.length ≤ height + 1 := (after_write_length act r (tapes k)).trans
      (Nat.add_le_add_right (bounded k) 1)
    have allLengths (j : K) : (updated j).length ≤ height + 1 := by
      by_cases h : j = k
      · subst j
        simpa only [updated, Function.update_self] using newLength
      · simpa only [updated, Function.update_of_ne h] using (bounded j).trans (Nat.le_succ height)
    obtain ⟨columns', layout', first⟩ := stack_action program act q r tapes columns layout
    obtain ⟨b, sim, rest⟩ := ih r' updated columns' layout' (height + 1) allLengths
    have depth : statementDepth (stRun act q) = statementDepth q + 1 := by cases act <;> rfl
    rw [step_run, depth]
    refine ⟨b, sim, widen (thenRun first rest) ?_⟩
    unfold statementClock
    rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm height 1]
    simp only [Nat.add_assoc]
    dsimp only [written] at newLength
    have oldLength := bounded k
    omega
  | load f q ih =>
    obtain ⟨b, sim, run⟩ := ih (f r) tapes columns layout height bounded
    exact ⟨b, sim, widen run (statementClock_mono (Nat.le_succ _) le_rfl)⟩
  | branch f p q hp hq =>
    cases h : f r with
    | false =>
      obtain ⟨b, sim, run⟩ := hq r tapes columns layout height bounded
      simp only [TM2.stepAux, trNormal, TM1.stepAux, h, Bool.cond_false, statementDepth]
      exact ⟨b, sim, widen run (statementClock_mono (by omega) le_rfl)⟩
    | true =>
      obtain ⟨b, sim, run⟩ := hp r tapes columns layout height bounded
      simp only [TM2.stepAux, trNormal, TM1.stepAux, h, Bool.cond_true, statementDepth]
      exact ⟨b, sim, widen run (statementClock_mono (by omega) le_rfl)⟩
  | goto f =>
    exact ⟨_, TrCfg.mk columns layout, widen ⟨EvalsToInTime.refl _ _⟩ (Nat.zero_le _)⟩
  | halt =>
    exact ⟨_, TrCfg.mk columns layout, widen ⟨EvalsToInTime.refl _ _⟩ (Nat.zero_le _)⟩

private theorem simulate_step [Fintype Λ] (program : Λ → TM2.Stmt Γ Λ σ)
    {a b : TM2.Cfg Γ Λ σ} {start : SimCfg Γ Λ σ} (related : TrCfg a start)
    (hs : TM2.step program a = some b) (height : Nat) (bounded : ∀ k, (a.stk k).length ≤ height) :
    ∃ finish, TrCfg b finish ∧ RunsIn (TM1.step (tr program)) start finish
      (statementClock (maxStatementDepth program) height + 1) := by
  obtain @⟨l, r, tapes, columns, layout⟩ := related
  cases l with
  | none => cases hs
  | some l =>
    change some (TM2.stepAux (program l) r tapes) = some b at hs
    cases hs
    obtain ⟨finish, sim, remainder⟩ := statement_timed program (program l) r tapes columns layout height bounded
    have first : TM1.step (tr program) ⟨some (.normal l), r, home columns⟩ =
        some (TM1.stepAux (trNormal (program l)) r (home columns)) := rfl
    have depth : statementDepth (program l) ≤ maxStatementDepth program :=
      Finset.le_sup (f := fun l => statementDepth (program l)) (Finset.mem_univ l)
    exact ⟨finish, sim, widen (thenRun (one first) remainder) (by
      have h := statementClock_mono depth (le_refl height); omega)⟩

/-- Upper bound for Mathlib's exact single-tape simulation. The largest
stack encountered in the run has length at most `height + time * depth`. -/
def simulationClock (depth height time : Nat) : Nat :=
  time * (depth * (2 * (height + time * depth + depth) + 2) + 1)

private theorem simulationClock_mono {depth height time bound : Nat} (h : time ≤ bound) :
    simulationClock depth height time ≤ simulationClock depth height bound := by
  unfold simulationClock
  have growth := Nat.mul_le_mul_right depth h
  have seek : 2 * (height + time * depth + depth) + 2 ≤ 2 * (height + bound * depth + depth) + 2 := by omega
  exact Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left depth seek) 1)

private theorem simulate_iterate [Fintype Λ] (program : Λ → TM2.Stmt Γ Λ σ) (n : Nat)
    {a b : TM2.Cfg Γ Λ σ} {start : SimCfg Γ Λ σ} (related : TrCfg a start)
    (h : (fun c : Option (TM2.Cfg Γ Λ σ) => c.bind (TM2.step program))^[n] (some a) = some b)
    (height : Nat) (bounded : ∀ k, (a.stk k).length ≤ height) :
    ∃ finish, TrCfg b finish ∧ RunsIn (TM1.step (tr program)) start finish
      (simulationClock (maxStatementDepth program) height n) := by
  induction n generalizing a start height with
  | zero =>
    change some a = some b at h
    cases h
    exact ⟨start, related, by simpa only [simulationClock, Nat.zero_mul] using
      (⟨EvalsToInTime.refl (TM1.step (tr program)) start⟩ : Nonempty (EvalsToInTime (TM1.step (tr program)) start (some start) 0))⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (fun c : Option (TM2.Cfg Γ Λ σ) => c.bind (TM2.step program))^[n] (TM2.step program a) = some b at h
    cases hs : TM2.step program a with
    | none =>
      rw [hs, Function.iterate_fixed (f := fun c : Option (TM2.Cfg Γ Λ σ) => c.bind (TM2.step program)) rfl] at h
      cases h
    | some next =>
      rw [hs] at h
      let depth := maxStatementDepth program
      obtain ⟨middle, sim, first⟩ := simulate_step program related hs height bounded
      have hb (k : K) : (next.stk k).length ≤ height + depth := by
        have length := stack_length_in_time program (show EvalsToInTime (TM2.step program) a (some next) 1 from
          ⟨⟨1, hs⟩, le_rfl⟩) k
        simpa only [Nat.one_mul, depth] using length.trans (Nat.add_le_add_right (bounded k) (1 * depth))
      obtain ⟨finish, sim', rest⟩ := ih sim h (height + depth) hb
      refine ⟨finish, sim', widen (thenRun first rest) ?_⟩
      change statementClock depth height + 1 + simulationClock depth (height + depth) n ≤ simulationClock depth height n.succ
      let finalHeight := height + (n + 1) * depth
      have reassociate : height + depth + n * depth = finalHeight := by dsimp only [finalHeight]; rw [Nat.add_mul, Nat.one_mul]; omega
      have oneStep : statementClock depth height + 1 ≤ statementClock depth finalHeight + 1 := by
        exact Nat.add_le_add_right (statementClock_mono le_rfl (Nat.le_add_right _ _)) _
      have leftover : simulationClock depth (height + depth) n = n * (statementClock depth finalHeight + 1) := by
        unfold simulationClock statementClock
        rw [reassociate]
      have full : simulationClock depth height n.succ = n * (statementClock depth finalHeight + 1) +
          (statementClock depth finalHeight + 1) := by
        unfold simulationClock statementClock
        change (n + 1) * (depth * (2 * (finalHeight + depth) + 2) + 1) = _
        rw [Nat.add_mul, Nat.one_mul]
      rw [leftover, full, Nat.add_comm]
      exact Nat.add_le_add_left oneStep _

/-- Simulate a whole clocked TM2 run by the single-tape machine from
`TM2to1`, with a quadratic clock for a fixed finite control. -/
theorem simulate_run [Fintype Λ] (program : Λ → TM2.Stmt Γ Λ σ) {time height : Nat}
    {a b : TM2.Cfg Γ Λ σ} {start : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ}
    (related : TrCfg a start) (bounded : ∀ k, (a.stk k).length ≤ height)
    (run : EvalsToInTime (TM2.step program) a (some b) time) :
    ∃ finish, TrCfg b finish ∧ Nonempty (EvalsToInTime (TM1.step (tr program)) start (some finish)
      (simulationClock (maxStatementDepth program) height time)) := by
  obtain ⟨finish, sim, simulated⟩ := simulate_iterate program run.steps related run.evals_in_steps height bounded
  exact ⟨finish, sim, widen simulated (simulationClock_mono run.steps_le_m)⟩

theorem simulationClock_le {d h t : Nat} (bound : h ≤ t) (positive : 0 < t) :
    simulationClock d h t ≤ (5 * (d + 1) ^ 2) * t ^ 2 := by
  have hD : d ≤ t * d := by simpa using (Nat.mul_le_mul_right d (show 1 ≤ t by omega))
  have length : h + t * d + d ≤ t + 2 * (t * d) := by omega
  have seek : 2 * (h + t * d + d) + 2 ≤ 4 * (d + 1) * t := by
    calc
      _ ≤ 4 * (t * d) + 4 * t := by omega
      _ = _ := by ring
  have per : d * (2 * (h + t * d + d) + 2) + 1 ≤ (5 * (d + 1) ^ 2) * t := by
    calc
      _ ≤ d * (4 * (d + 1) * t) + t := Nat.add_le_add (Nat.mul_le_mul_left d seek) (by omega)
      _ = (d * (4 * (d + 1)) + 1) * t := by ring
      _ ≤ _ := Nat.mul_le_mul_right t (by nlinarith only [Nat.zero_le d, Nat.zero_le (d ^ 2)])
  calc
    simulationClock d h t ≤ t * ((5 * (d + 1) ^ 2) * t) := Nat.mul_le_mul_left t per
    _ = _ := by ring

end NPOracle.TimedStackSimulation
