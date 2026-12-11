import Theoretical.Rank.NondeterministicTimeModel
import Theoretical.Rank.RankNondeterministic

namespace NPOracle.RankNondeterministic

open Turing NondeterministicTime

abbrev choiceMachine (global : Bool) : FinTM2 where
  K := RankVerifierTM.Stack
  Γ := RankVerifierTM.Alphabet
  Λ := Label
  σ := RankVerifierTM.Register
  k₀ := .source
  k₁ := .answer
  main := .scan
  initialState := .bit none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions global none

@[instance_reducible] private def workFiniteness : ∀ k : RankVerifierTM.Stack, Fintype (RankVerifierTM.Alphabet k) := by
  intro k
  cases k with
  | compiler s =>
    cases s with
    | header t => cases t <;> infer_instance
    | compiler t => cases t <;> infer_instance
    | _ => infer_instance
  | guard s => cases s <;> infer_instance
  | rows s =>
    cases s with
    | row t =>
      cases t with
      | evaluator u => cases u <;> infer_instance
      | _ => infer_instance
    | _ => infer_instance
  | pairs s =>
    cases s with
    | pair t => cases t <;> infer_instance
    | _ => infer_instance
  | signCheck s =>
    cases s with
    | row t =>
      cases t with
      | coordinate u =>
        cases u with
        | row v =>
          cases v with
          | evaluator s => cases s <;> infer_instance
          | _ => infer_instance
        | _ => infer_instance
      | _ => infer_instance
    | _ => infer_instance
  | expand s =>
    cases s with
    | header t => cases t <;> infer_instance
    | _ => infer_instance
  | _ => infer_instance

abbrev machine (global : Bool) : Machine where
  base := choiceMachine global
  workAlphabets := workFiniteness
  inputAlphabet := Equiv.refl Bool
  Choice := Option Bool
  choiceFinite := inferInstance
  instructions := instructions global
  accept v := match v with
    | .result b => b
    | _ => false

private theorem machine_start (global : Bool) (input : List Bool) :
    (machine global).start input = initial input := by
  have unchanged : input.map (Equiv.refl Bool).symm = input := List.map_id input
  have raw : (initList (choiceMachine global) input : Cfg) = initial input := by
    unfold initList initial
    congr 1
    funext k
    cases k <;> rfl
  change (initList (choiceMachine global) (input.map (Equiv.refl Bool).symm) : Cfg) = initial input
  exact (congrArg (fun bits : List Bool => (initList (choiceMachine global) bits : Cfg)) unchanged).trans raw

private theorem machine_run (global : Bool) (a b : Cfg) (steps : Nat) :
    NondeterministicTime.Run (step global) a steps b ↔ Run global a steps b := by
  constructor
  · intro h
    induction h with
    | refl c => exact @Run.refl global c
    | step choice move _ ih => exact Run.head choice move ih
  · intro h
    induction h with
    | refl c => exact NondeterministicTime.Run.refl _
    | head choice move _ ih => exact NondeterministicTime.Run.step choice move ih

theorem machine_acceptance (global : Bool) (input : List Bool) (clock : Nat) :
    (machine global).acceptsWithin input clock ↔ AcceptsWithin global input clock := by
  have stepSame : (machine global).step = step global := by
    funext choice c
    rfl
  have acceptSame (c : Cfg) :
      (machine global).accept c.var = RankVerifierTM.accepted ⟨none, c.var, c.stk⟩ := by
    cases c.var <;> rfl
  simp only [Machine.acceptsWithin, machine_start, stepSame, AcceptsWithin]
  constructor
  · rintro ⟨c, time, run, bound, halt, accept⟩
    exact ⟨c, time, (machine_run global _ _ _).mp run, bound, halt, (acceptSame c).symm.trans accept⟩
  · rintro ⟨c, time, run, bound, halt, accept⟩
    exact ⟨c, time, (machine_run global _ _ _).mpr run, bound, halt, (acceptSame c).trans accept⟩

theorem actual_exponential_time :
    NTIME₂ (fun length => 2 ^ (10 * length + 30)) ActualRankEncoding.Language :=
  ⟨machine false, fun word => (actual_language word).trans (machine_acceptance false word _).symm⟩

theorem global_exponential_time :
    NTIME₂ (fun length => 2 ^ (50 * length + 31)) GlobalRankEncoding.Language :=
  ⟨machine true, fun word => (global_language word).trans (machine_acceptance true word _).symm⟩

theorem actual_in_nexp : NEXP₂ ActualRankEncoding.Language := by
  refine ⟨Polynomial.C 10 * Polynomial.X + Polynomial.C 30, ?_⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using actual_exponential_time

theorem global_in_nexp : NEXP₂ GlobalRankEncoding.Language := by
  refine ⟨Polynomial.C 50 * Polynomial.X + Polynomial.C 31, ?_⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using global_exponential_time

end NPOracle.RankNondeterministic
