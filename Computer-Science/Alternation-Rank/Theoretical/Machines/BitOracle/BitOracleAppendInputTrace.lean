import Theoretical.Machines.BitOracle.BitOracleAppendInputStep
import Theoretical.Machines.BitOracle.BitOracleTrace

namespace NPOracle.BitOracleAppendInput

open Turing StateTransition BitOracleTime

variable {A : Machine} {B : FinTM2}
  {input : A.base.Γ A.base.k₀ = Bool} {output : A.base.Γ A.base.k₁ = Bool}
  {postInput : B.Γ B.k₀ = Bool} {postOutput : B.Γ B.k₁ ≃ Bool}
  {oracle : List Bool → Bool}

abbrev Traces (input : A.base.Γ A.base.k₀ = Bool) (output : A.base.Γ A.base.k₁ = Bool)
    (postInput : B.Γ B.k₀ = Bool) (postOutput : B.Γ B.k₁ ≃ Bool) (oracle : List Bool → Bool)
    (a b : Cfg A.base B) (time : Nat) (queries : List (List Bool)) : Prop :=
  TraceWithin (Step input output postInput postOutput oracle)
    (machine A B input output postInput postOutput).queryAt a b time queries

theorem no_query {c : Cfg A.base B} {l : Label A.base.Λ B.Λ} (atLabel : c.l = some l) (silent : calls A l = false) :
    (machine A B input output postInput postOutput).queryAt c = none := by
  unfold Machine.queryAt
  rw [atLabel]
  change (if calls A l then _ else _) = _
  simp only [silent, Bool.false_eq_true, ↓reduceIte]

theorem trace_quiet {a b : Cfg A.base B} {l : Label A.base.Λ B.Λ} (atLabel : a.l = some l) (silent : calls A l = false)
    (run : Step input output postInput postOutput oracle a = some b) :
    Traces input output postInput postOutput oracle a b 1 [] := by
  simpa only [Traces, no_query (input := input) (output := output) (postInput := postInput) (postOutput := postOutput) atLabel silent,
    Option.toList_none] using trace_single (α := Cfg A.base B)
      (ask := (machine A B input output postInput postOutput).queryAt) run

private theorem core_query (frame : ∀ k, List (Alphabet A.base B k)) (c : A.base.Cfg) (ready : c.l ≠ none) :
    (machine A B input output postInput postOutput).queryAt
      (StackPhaseLink.image (oraclePhase A.base B) frame c) = A.queryAt c := by
  obtain ⟨l, reg, tapes⟩ := c
  cases l with
  | none => exact False.elim (ready rfl)
  | some l =>
    let p := oraclePhase A.base B
    let c : TM2.Cfg A.base.Γ A.base.Λ A.base.σ := ⟨some l, reg, tapes⟩
    change (if A.calls l then some (((StackPhaseLink.image p frame c).stk (.inr (.inl A.queryStack))).map A.queryAlphabet)
      else none) = (if A.calls l then some ((tapes A.queryStack).map A.queryAlphabet) else none)
    have reads : (StackPhaseLink.image p frame c).stk (.inr (.inl A.queryStack)) = tapes A.queryStack :=
      StackPhaseLink.place_here p (oracle_inj (A := A) (B := B)) frame tapes A.queryStack
    rw [reads]

theorem ordinary_trace {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (p : StackPhaseLink.Phase Γ Λ σ (Alphabet A.base B) (Label A.base.Λ B.Λ) (Register A.base B))
    (inj : Function.Injective p.slot) (reg : ∀ s, p.load (p.save s) = s) (regular : ∀ l, calls A (p.label l) = false)
    (src : Λ → TM2.Stmt Γ Λ σ)
    (instruction : ∀ l, instructions A.base B input output postInput (p.label l) = StackPhaseLink.code p (src l))
    (frame : ∀ k, List (Alphabet A.base B k)) {a b : TM2.Cfg Γ Λ σ} {time : Nat}
    (run : Nonempty (EvalsToInTime (TM2.step src) a (some b) time)) :
    Traces input output postInput postOutput oracle (StackPhaseLink.image p frame a) (StackPhaseLink.image p frame b) time [] := by
  refine (TraceWithin.of_ordinary_run run).map (nextStep := Step input output postInput postOutput oracle)
    (nextAsk := (machine A B input output postInput postOutput).queryAt) (StackPhaseLink.image p frame)
    (fun _ _ h => ordinary_step p inj reg regular src instruction frame h) (fun x _ h => ?_)
  obtain ⟨l, regValue, tapes⟩ := x
  cases l with
  | none => cases h
  | some l => exact no_query (l := p.label l) rfl (regular l)

theorem copy_trace (p : CopyPhase A.base B)
    (inj : Function.Injective p.slot) (reg : ∀ s, p.load (p.save s) = s)
    (regular : ∀ l, calls A (p.label l) = false)
    (instruction : ∀ l, instructions A.base B input output postInput (p.label l) =
      StackPhaseLink.code p (StackCopyTM.instructions l))
    (frame : ∀ k, List (Alphabet A.base B k)) (src dst : List Bool) :
    Traces input output postInput postOutput oracle (StackPhaseLink.image p frame (StackCopyTM.start src dst))
      (StackPhaseLink.image p frame (StackCopyTM.final src dst)) (2 * (src.length + 1)) [] :=
  ordinary_trace p inj reg regular StackCopyTM.instructions instruction frame (StackCopyTM.run_copy src dst)

theorem oracle_trace (frame : ∀ k, List (Alphabet A.base B k))
    {a b : A.base.Cfg} {time : Nat} {queries : List (List Bool)}
    (run : TraceWithin (A.step oracle) A.queryAt a b time queries) :
    Traces input output postInput postOutput oracle
      (StackPhaseLink.image (oraclePhase A.base B) frame a) (StackPhaseLink.image (oraclePhase A.base B) frame b)
      time queries :=
  run.map (nextStep := Step input output postInput postOutput oracle)
    (nextAsk := (machine A B input output postInput postOutput).queryAt)
    (fun c : A.base.Cfg => StackPhaseLink.image (oraclePhase A.base B) frame c)
    (fun _ _ h => oracle_step frame h) (fun x _ h => core_query frame x (by
      intro ended
      have noStep : A.step oracle x = none := by simp [Machine.step, ended]
      rw [noStep] at h
      cases h))

end NPOracle.BitOracleAppendInput
