import Theoretical.Machines.BitOracle.BitOraclePrecompose
import Theoretical.Machines.BitOracle.BitOracleTrace

namespace NPOracle.BitOraclePrecompose

open Turing StateTransition BitMachineCompose BitOracleTime

variable {A : FinTM2} {input : A.Γ A.k₀ ≃ Bool} {output : A.Γ A.k₁ ≃ Bool} {B : Machine}
  {oracle : List Bool → Bool}

abbrev Traces (input : A.Γ A.k₀ ≃ Bool) (output : A.Γ A.k₁ ≃ Bool) (B : Machine)
    (oracle : List Bool → Bool) (a b : Cfg A B.base) (time : Nat) (queries : List (List Bool)) :=
  TraceWithin (Step input output B oracle) (machine A input output B).queryAt a b time queries

private theorem query_none {c : Cfg A B.base} {label : Label A.Λ B.base.Λ}
    (whereAt : c.l = some label) (silent : calls B label = false) :
    (machine A input output B).queryAt c = none := by
  unfold Machine.queryAt
  rw [whereAt]
  change (if calls B label then _ else _) = _
  simp only [silent, Bool.false_eq_true, ↓reduceIte]

private theorem second_query (c : B.base.Cfg) (halted : c.l ≠ none) :
    (machine A input output B).queryAt (secondImage A B c) = B.queryAt c := by
  obtain ⟨l, reg, tapes⟩ := c
  cases l with
  | none => exact False.elim (halted rfl)
  | some l =>
    let c : TM2.Cfg B.base.Γ B.base.Λ B.base.σ := ⟨some l, reg, tapes⟩
    change (if B.calls l then some (((secondImage A B c).stk (.inr (some B.queryStack))).map B.queryAlphabet)
      else none) = (if B.calls l then some ((tapes B.queryStack).map B.queryAlphabet) else none)
    rw [second_stack c]

private theorem quiet {a b : Cfg A B.base} {label : Label A.Λ B.base.Λ}
    (whereAt : a.l = some label) (silent : calls B label = false)
    (h : (BitMachineCompose.machine A B.base output B.inputAlphabet).step a = some b) :
    Traces input output B oracle a b 1 [] := by
  have ran : Step input output B oracle a = some b := (ordinary whereAt silent).trans h
  simpa only [query_none (input := input) (output := output) whereAt silent, Option.toList_none] using
    trace_single (ask := (machine A input output B).queryAt) ran

private theorem save_trace (src : List (A.Γ A.k₁)) (scratch : List Bool) :
    Traces input output B oracle (bridge A B.base .save src scratch [])
      (bridge A B.base .restore [] ((src.map output).reverse ++ scratch) []) (src.length + 1) [] := by
  induction src generalizing scratch with
  | nil => exact quiet (label := .save) rfl rfl (save_last scratch)
  | cons bit src ih =>
    have run := (quiet (input := input) (oracle := oracle) (label := .save) rfl rfl
      (save_step bit src scratch)).follow (ih (output bit :: scratch))
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      List.nil_append, Nat.add_comm 1 (src.length + 1)] using run

private theorem restore_trace (src : List Bool) (dst : List (B.base.Γ B.base.k₀)) :
    Traces input output B oracle (bridge A B.base .restore [] src dst)
      (secondImage A B (initList B.base (src.reverse.map B.inputAlphabet.symm ++ dst))) (src.length + 1) [] := by
  induction src generalizing dst with
  | nil => exact quiet (label := .restore) rfl rfl (restore_last dst)
  | cons bit src ih =>
    have run := (quiet (input := input) (oracle := oracle) (label := .restore) rfl rfl
      (restore_step bit src dst)).follow (ih (B.inputAlphabet.symm bit :: dst))
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.nil_append, List.length_cons, Nat.add_comm 1 (src.length + 1)] using run

private theorem bridge_trace (word : List Bool) :
    Traces input output B oracle (bridge A B.base .save (word.map output.symm) [] [])
      (secondImage A B (initList B.base (word.map B.inputAlphabet.symm))) (2 * (word.length + 1)) [] := by
  have restored : (word.map output.symm).map output = word := by simp [List.map_map, Function.comp_def]
  have save := save_trace (input := input) (output := output) (B := B) (oracle := oracle) (word.map output.symm) []
  simp only [restored, List.append_nil, List.length_map] at save
  have restore := restore_trace (input := input) (output := output) (B := B) (oracle := oracle) word.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at restore
  rw [two_mul]
  exact save.follow restore

/-- The deterministic preprocessor and its raw tape transfer add no
oracle instructions to the original computation's exact query list. -/
theorem precompose_trace (data : List (A.Γ A.k₀)) (mid : List Bool) (target : B.base.Cfg)
    (halted : target.l = none) (p q : Nat) (queries : List (List Bool))
    (first : TM2OutputsInTime A data (some (mid.map output.symm)) p)
    (second : TraceWithin (B.step oracle) B.queryAt (initList B.base (mid.map B.inputAlphabet.symm)) target q queries) :
    Traces input output B oracle (initList (machine A input output B).base data)
      (finished A B target) (p + q + 2 * mid.length + 4) queries := by
  have start := TraceWithin.of_ordinary_run ⟨first⟩
  have front := start.map (nextStep := Step input output B oracle) (nextAsk := (machine A input output B).queryAt)
    (firstImage A B) (fun _ _ h => first_step h) (fun x y h => by
      obtain ⟨label, reg, tapes⟩ := x
      cases label with
      | none => cases h
      | some l => exact query_none (label := .first l) rfl rfl)
  have enter := quiet (input := input) (oracle := oracle) (label := .begin)
    (show (firstImage A B (haltList A (mid.map output.symm))).l = some .begin from rfl) rfl
    (bridge_start (out := output) (inp := B.inputAlphabet) (mid.map output.symm))
  have bridge := bridge_trace (input := input) (output := output) (B := B) (oracle := oracle) mid
  have core := second.map (nextStep := Step input output B oracle) (nextAsk := (machine A input output B).queryAt)
    (secondImage A B) (fun _ _ h => second_step h) (fun x y h => second_query x (by
      intro ended
      have noStep : B.step oracle x = none := by simp [Machine.step, ended]
      rw [noStep] at h
      cases h))
  have atFinish : (secondImage A B target).l = some .finish := by
    simp only [secondImage, StackPhaseLink.image, halted, Option.elim_none, secondPhase]
  have finish : Traces input output B oracle (secondImage A B target) (finished A B target) 1 [] := by
    simpa only [query_none (input := input) (output := output) atFinish rfl, Option.toList_none] using
      trace_single (ask := (machine A input output B).queryAt) (finish_step target halted)
  have full := (((front.follow enter).follow bridge).follow core).follow finish
  have time : p + 1 + 2 * (mid.length + 1) + q + 1 = p + q + 2 * mid.length + 4 := by omega
  have startCfg : firstImage A B (initList A data) = initList (machine A input output B).base data :=
    first_start (out := output) (inp := B.inputAlphabet) data
  rw [time, startCfg] at full
  simpa only [List.nil_append, List.append_nil] using full

end NPOracle.BitOraclePrecompose
