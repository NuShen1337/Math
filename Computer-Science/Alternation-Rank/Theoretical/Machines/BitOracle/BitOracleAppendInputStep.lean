import Theoretical.Machines.BitOracle.BitOracleAppendInputModel
import Theoretical.Machines.Core.StackCopyTM
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.BitOracleAppendInput

open Turing StateTransition

variable {A : BitOracleTime.Machine} {B : FinTM2}
  {input : A.base.Γ A.base.k₀ = Bool} {output : A.base.Γ A.base.k₁ = Bool}
  {postInput : B.Γ B.k₀ = Bool} {postOutput : B.Γ B.k₁ ≃ Bool}
  {oracle : List Bool → Bool}

abbrev Step (input : A.base.Γ A.base.k₀ = Bool) (output : A.base.Γ A.base.k₁ = Bool)
    (postInput : B.Γ B.k₀ = Bool) (postOutput : B.Γ B.k₁ ≃ Bool) (oracle : List Bool → Bool)
    (c : Cfg A.base B) : Option (Cfg A.base B) :=
  (machine A B input output postInput postOutput).step oracle c

local notation "controllerStep" => Step input output postInput postOutput oracle

abbrev RunsIn (input : A.base.Γ A.base.k₀ = Bool) (output : A.base.Γ A.base.k₁ = Bool)
    (postInput : B.Γ B.k₀ = Bool) (postOutput : B.Γ B.k₁ ≃ Bool) (oracle : List Bool → Bool)
    (a b : Cfg A.base B) (t : Nat) : Prop :=
  Nonempty (EvalsToInTime (Step input output postInput postOutput oracle) a (some b) t)

theorem one {a b : Cfg A.base B} (h : controllerStep a = some b) :
    RunsIn input output postInput postOutput oracle a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow {a b c : Cfg A.base B} {p q : Nat}
    (first : RunsIn input output postInput postOutput oracle a b p)
    (second : RunsIn input output postInput postOutput oracle b c q) :
    RunsIn input output postInput postOutput oracle a c (p + q) := by
  obtain ⟨first⟩ := first
  obtain ⟨second⟩ := second
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans controllerStep p q _ _ _ first second⟩

theorem ordinary {c : Cfg A.base B} {l : Label A.base.Λ B.Λ}
    (atLabel : c.l = some l) (quiet : calls A l = false) :
    controllerStep c = (base A.base B input output postInput).step c := by
  unfold Step BitOracleTime.Machine.step
  rw [atLabel]
  change (if calls A l then _ else _) = _
  simp only [quiet, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem duplicate_inj : Function.Injective (duplicatePhase A.base B input).slot := by
  intro x y equality
  cases x <;> cases y <;> cases equality <;> rfl

theorem reply_inj : Function.Injective (replyPhase A.base B output postInput).slot := by
  intro x y equality
  cases x <;> cases y <;> cases equality <;> rfl

theorem prepend_inj : Function.Injective (prependPhase A.base B postInput).slot := by
  intro x y equality
  cases x <;> cases y <;> cases equality <;> rfl

theorem oracle_inj : Function.Injective (oraclePhase A.base B).slot :=
  fun _ _ equation => Sum.inl.inj (Sum.inr.inj equation)

theorem post_inj : Function.Injective (postPhase A.base B).slot :=
  fun _ _ equation => Sum.inr.inj (Sum.inr.inj equation)

theorem ordinary_step {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (p : StackPhaseLink.Phase Γ Λ σ (Alphabet A.base B) (Label A.base.Λ B.Λ) (Register A.base B))
    (inj : Function.Injective p.slot) (reg : ∀ s, p.load (p.save s) = s)
    (regular : ∀ l, calls A (p.label l) = false)
    (src : Λ → TM2.Stmt Γ Λ σ)
    (instruction : ∀ l, instructions A.base B input output postInput (p.label l) = StackPhaseLink.code p (src l))
    (frame : ∀ k, List (Alphabet A.base B k))
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step src a = some b) :
    controllerStep (StackPhaseLink.image p frame a) = some (StackPhaseLink.image p frame b) := by
  obtain ⟨l, regValue, stackValues⟩ := a
  cases l with
  | none => cases h
  | some l =>
    rw [ordinary (l := p.label l) rfl (regular l)]
    exact StackPhaseLink.embed_step p inj reg frame src (instructions A.base B input output postInput) instruction h

theorem ordinary_run {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (p : StackPhaseLink.Phase Γ Λ σ (Alphabet A.base B) (Label A.base.Λ B.Λ) (Register A.base B))
    (inj : Function.Injective p.slot) (reg : ∀ s, p.load (p.save s) = s) (regular : ∀ l, calls A (p.label l) = false)
    (src : Λ → TM2.Stmt Γ Λ σ)
    (instruction : ∀ l, instructions A.base B input output postInput (p.label l) = StackPhaseLink.code p (src l))
    (frame : ∀ k, List (Alphabet A.base B k)) {a b : TM2.Cfg Γ Λ σ} {time : Nat}
    (run : Nonempty (EvalsToInTime (TM2.step src) a (some b) time)) :
    RunsIn input output postInput postOutput oracle (StackPhaseLink.image p frame a) (StackPhaseLink.image p frame b) time :=
  map_timed_run (StackPhaseLink.image p frame) (fun _ _ h => ordinary_step p inj reg regular src instruction frame h) run

theorem copy_run (p : CopyPhase A.base B)
    (inj : Function.Injective p.slot) (reg : ∀ s, p.load (p.save s) = s)
    (regular : ∀ l, calls A (p.label l) = false)
    (instruction : ∀ l, instructions A.base B input output postInput (p.label l) =
      StackPhaseLink.code p (StackCopyTM.instructions l))
    (frame : ∀ k, List (Alphabet A.base B k)) (src dst : List Bool) :
    RunsIn input output postInput postOutput oracle (StackPhaseLink.image p frame (StackCopyTM.start src dst))
      (StackPhaseLink.image p frame (StackCopyTM.final src dst)) (2 * (src.length + 1)) :=
  ordinary_run p inj reg regular StackCopyTM.instructions instruction frame (StackCopyTM.run_copy src dst)

theorem oracle_step (frame : ∀ k, List (Alphabet A.base B k))
    {a b : A.base.Cfg} (h : A.step oracle a = some b) :
    controllerStep (StackPhaseLink.image (oraclePhase A.base B) frame a) =
      some (StackPhaseLink.image (oraclePhase A.base B) frame b) := by
  let p := oraclePhase A.base B
  obtain ⟨l, reg, tape⟩ := a
  cases l with
  | none => cases h
  | some l =>
    let c : TM2.Cfg A.base.Γ A.base.Λ A.base.σ := ⟨some l, reg, tape⟩
    have reads : (StackPhaseLink.image p frame c).stk (.inr (.inl A.queryStack)) = tape A.queryStack :=
      StackPhaseLink.place_here p (oracle_inj (A := A) (B := B)) frame tape A.queryStack
    cases ask : A.calls l with
    | false =>
      have source : A.base.step c = some b := by
        simpa only [c, BitOracleTime.Machine.step, ask, Bool.false_eq_true, ↓reduceIte] using h
      change controllerStep (StackPhaseLink.image p frame c) = _
      rw [ordinary (l := .oracle l) rfl ask]
      exact StackPhaseLink.embed_step p (oracle_inj (A := A) (B := B)) (fun _ => rfl) frame A.base.m
        (instructions A.base B input output postInput) (fun _ => rfl) source
    | true =>
      let answer := oracle ((tape A.queryStack).map A.queryAlphabet)
      have source : (some (TM2.stepAux (A.resume l answer) reg tape) : Option A.base.Cfg) = some b := by
        simpa only [BitOracleTime.Machine.step, ask, ↓reduceIte, answer] using h
      have semantic := StackPhaseLink.code_aux p (oracle_inj (A := A) (B := B))
        (fun _ => rfl) frame (A.resume l answer) reg tape
      change controllerStep (StackPhaseLink.image p frame c) = _
      show (if A.calls l then some (TM2.stepAux (StackPhaseLink.code p
        (A.resume l (oracle (((StackPhaseLink.image p frame c).stk (.inr (.inl A.queryStack))).map A.queryAlphabet))))
        (StackPhaseLink.image p frame c).var (StackPhaseLink.image p frame c).stk) else _) = _
      simp only [reads, ask, ↓reduceIte]
      rw [← Option.some.inj source]
      exact congrArg some semantic

theorem oracle_run (frame : ∀ k, List (Alphabet A.base B k))
    {a b : A.base.Cfg} {time : Nat} (run : Nonempty (EvalsToInTime (A.step oracle) a (some b) time)) :
    RunsIn input output postInput postOutput oracle
      (StackPhaseLink.image (oraclePhase A.base B) frame a) (StackPhaseLink.image (oraclePhase A.base B) frame b) time :=
  map_timed_run (fun c : A.base.Cfg => StackPhaseLink.image (oraclePhase A.base B) frame c)
    (fun _ _ h => oracle_step frame h) run

end NPOracle.BitOracleAppendInput
