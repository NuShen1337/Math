import Theoretical.Machines.Core.ClockedTM2MachineModel
import Theoretical.Machines.Core.ClockedTM2Budget

namespace NPOracle.ClockedTM2Budget.Machine

open Turing NondeterministicTime

variable {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K]
variable {program : Choice → Λ → TM2.Stmt Γ Λ σ}

theorem UniformRun.to_run {S C : Type} {next : C → S → Option S} {a b : S} {time : Nat}
    (p : UniformRun next a time b) (choice : C) : Run next a time b := by
  induction p with
  | refl a => exact .refl _
  | step first rest ih => exact .step choice (first choice) ih

theorem append_run {S C : Type} {next : C → S → Option S} {a b c : S} {m n : Nat}
    (p : Run next a m b) (q : Run next b n c) : Run next a (m + n) c := by
  induction p with
  | refl a => simpa only [Nat.zero_add] using q
  | @step a b c m chosen one more ih =>
    simpa only [Nat.add_right_comm m 1 n] using Run.step chosen one (ih q)

/-- An accepting run cannot be shorter than a deterministic prefix of
the current execution. The remainder starts at the last prefix state. -/
theorem UniformRun.drop_prefix {S C : Type} [Nonempty C] {next : C → S → Option S} {a b c : S}
    {ticks elapsed : Nat} (segment : UniformRun next a ticks b) (actual : Run next a elapsed c)
    (terminal : ∀ choice, next choice c = none) :
    ∃ rest, elapsed = ticks + rest ∧ Run next b rest c := by
  induction segment generalizing elapsed c with
  | refl a => exact ⟨elapsed, (Nat.zero_add _).symm, actual⟩
  | @step a middle last ticks advance segment ih =>
    cases actual with
    | refl =>
      have contradiction := (advance Classical.ofNonempty).symm.trans (terminal Classical.ofNonempty)
      cases contradiction
    | @step _ target _ elapsed choice move tail =>
      have eq := (advance choice).symm.trans move
      injection eq with position
      subst target
      obtain ⟨rest, counted, remains⟩ := ih tail terminal
      exact ⟨rest, by omega, remains⟩

local macro "fuel_step" : tactic =>
  `(tactic| simp [step, instructions, TM2.step, TM2.stepAux, config, tapes, jump, readBit, reject] <;>
    congr <;> funext k <;> cases k <;> rfl)

private theorem restore (l : Λ) (r : σ) (base : Tapes Γ) (digits : List Bool) (count : Nat) :
    UniformRun (step program)
      (config (some (.restore l)) r base digits (List.replicate count true)) (count + 1)
      (config (some (.execute l)) r base (List.replicate count true ++ digits) []) := by
  induction count generalizing digits with
  | zero => exact .step (fun _ => by fuel_step) (.refl _)
  | succ count ih =>
    have eq : List.replicate (count + 1) true ++ digits = List.replicate count true ++ true :: digits := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [eq]
    refine .step (b := config (some (.restore l)) r base (true :: digits) (List.replicate count true))
      (fun _ => ?_) (ih (true :: digits))
    rw [List.replicate_succ]
    fuel_step

/-- A successful scan and rewind implement the full-width binary
decrement, using the same control for every choice until execution. -/
theorem borrow_success (l : Λ) (r : σ) (base : Tapes Γ) (digits out : List Bool) (count : Nat)
    (decremented : BinaryWord.decrement digits = some out) :
    ∃ time ≤ 2 * digits.length + count + 1, UniformRun (step program)
      (config (some (.borrow l)) r base digits (List.replicate count true)) time
      (config (some (.execute l)) r base (List.replicate count true ++ out) []) := by
  induction digits generalizing count out with
  | nil => simp [BinaryWord.decrement] at decremented
  | cons b rest ih =>
    cases b
    · cases lower : BinaryWord.decrement rest with
      | none => simp [BinaryWord.decrement, lower] at decremented
      | some restOut =>
        have eq : true :: restOut = out := by simpa [BinaryWord.decrement, lower] using decremented
        subst out
        have padded : List.replicate count true ++ true :: restOut =
            List.replicate (count + 1) true ++ restOut := by
          rw [List.replicate_succ', List.append_assoc]
          rfl
        rw [padded]
        obtain ⟨time, bound, later⟩ := ih restOut (count + 1) lower
        refine ⟨time + 1, ?_, .step (fun _ => ?_) later⟩
        · simp only [List.length_cons]
          omega
        · rw [List.replicate_succ]
          fuel_step
    · have eq : false :: rest = out := by simpa [BinaryWord.decrement] using decremented
      subst out
      refine ⟨count + 2, ?_, .step (fun _ => ?_) (restore l r base (false :: rest) count)⟩
      · simp only [List.length_cons]
        omega
      · fuel_step

theorem borrow_exhausted (l : Λ) (r : σ) (base : Tapes Γ) (digits : List Bool) (count : Nat)
    (decremented : BinaryWord.decrement digits = none) :
    UniformRun (step program) (config (some (.borrow l)) r base digits (List.replicate count true))
      (digits.length + 1) (config none r base [] (List.replicate (count + digits.length) true) true) := by
  induction digits generalizing count with
  | nil => exact .step (fun _ => by fuel_step) (.refl _)
  | cons b rest ih =>
    cases b
    · have remains : BinaryWord.decrement rest = none := by simpa [BinaryWord.decrement] using decremented
      have later := ih (count + 1) remains
      rw [show count + (false :: rest).length = count + 1 + rest.length by simp only [List.length_cons]; omega]
      refine .step (fun _ => ?_) later
      rw [List.replicate_succ]
      fuel_step
    · simp [BinaryWord.decrement] at decremented

private def frame (fuel scratch : List Bool) : (k : Slot K) → List (Alphabet Γ k)
  | .base _ => []
  | .fuel => fuel
  | .scratch => scratch

omit [DecidableEq K] in
private theorem place_eq (base : Tapes Γ) (fuel scratch : List Bool) :
    StackPhaseLink.place (embed (Λ := Λ) (σ := σ)) (frame fuel scratch) base = tapes base fuel scratch := by
  apply StackPhaseLink.place_agrees _ (by intro a b eq; exact Slot.base.inj eq)
  · intro k
    rfl
  · intro k outside
    cases k with
    | base k => exact False.elim (outside ⟨k, rfl⟩)
    | fuel | scratch => rfl

private theorem execute_step (program : Choice → Λ → TM2.Stmt Γ Λ σ) (choice : Choice)
    (label : Λ) (r : σ) (base : Tapes Γ) (fuel : List Bool)
    (c : Turing.TM2.Cfg Γ Λ σ) (result : TM2.stepAux (program choice label) r base = c) :
    step program (some choice) (config (some (.execute label)) r base fuel []) =
      some (config (some (c.l.elim .finish .borrow)) c.var c.stk fuel []) := by
  change some (TM2.stepAux (StackPhaseLink.code embed (program choice label)) (Register.mk r none false)
    (tapes base fuel [])) = _
  rw [← place_eq (Λ := Λ) (σ := σ) base fuel []]
  have unfolds := StackPhaseLink.code_aux (embed (Γ := Γ) (Λ := Λ) (σ := σ))
    (by intro a b eq; exact Slot.base.inj eq) (fun _ => rfl) (frame fuel []) (program choice label) r base
  change some (TM2.stepAux (StackPhaseLink.code embed (program choice label)) ((embed (Γ := Γ) (Λ := Λ)).save r)
    (StackPhaseLink.place embed (frame fuel []) base)) = _
  rw [unfolds, result]
  simp only [StackPhaseLink.image, place_eq]
  rfl

/-- Implement one fuel-guarded transition by actual stack-machine
steps, with the next clock encoded in the same width. -/
theorem realize_guarded_step (program : Choice → Λ → TM2.Stmt Γ Λ σ) (choice : Choice)
    {a b : Configuration (TM2.Cfg Γ Λ σ)}
    (actual : transition (fun c => TM2.step (program c)) choice a = some b) :
    ∃ time ≤ finishCost a.fuel.length,
      Run (step program) (ready a.state a.fuel) time (ready b.state b.fuel) := by
  obtain ⟨original, remaining⟩ := transition_decompose choice actual
  obtain ⟨⟨label, r, base⟩, fuel⟩ := a
  cases label with
  | none => cases original
  | some l =>
    change BinaryWord.decrement fuel = some b.fuel at remaining
    obtain ⟨time, small, control⟩ := borrow_success (program := program) l r base fuel b.fuel 0 remaining
    have first : Run (step program) (config (some (.borrow l)) r base fuel []) time
        (config (some (.execute l)) r base b.fuel []) := control.to_run none
    change some (TM2.stepAux (program choice l) r base) = some b.state at original
    have next := execute_step program choice l r base b.fuel b.state (Option.some.inj original)
    have run := append_run first (Run.step (some choice) next (Run.refl _))
    rw [Nat.add_zero] at run
    cases label : b.state.l with
    | none =>
      have last : step program none (config (some .finish) b.state.var b.state.stk b.fuel []) =
          some (ready b.state b.fuel) := by
        simp [ready, label, step, TM2.step, TM2.stepAux, config, instructions]
      simp only [label, Option.elim_none] at run
      have finish : Run (step program) (config (some .finish) b.state.var b.state.stk b.fuel []) 1 (ready b.state b.fuel) :=
        .step none last (.refl _)
      refine ⟨(time + 1) + 1, ?_, append_run run finish⟩
      change time + 1 + 1 ≤ 2 * fuel.length + 3
      omega
    | some nextLabel =>
      have intermediate : config (some (b.state.l.elim .finish .borrow)) b.state.var b.state.stk b.fuel [] =
          ready b.state b.fuel := by simp [ready, label]
      rw [intermediate] at run
      refine ⟨time + 1, ?_, run⟩
      change time + 1 ≤ 2 * fuel.length + 3
      omega

theorem realize_guarded_run (program : Choice → Λ → TM2.Stmt Γ Λ σ)
    {a b : Configuration (TM2.Cfg Γ Λ σ)} {ticks : Nat}
    (run : Run (transition (fun c => TM2.step (program c))) a ticks b) :
    ∃ time ≤ ticks * finishCost a.fuel.length,
      Run (step program) (ready a.state a.fuel) time (ready b.state b.fuel) := by
  induction run with
  | refl a => exact ⟨0, Nat.zero_le _, .refl _⟩
  | @step a b c ticks choice move tail ih =>
    obtain ⟨m, hm, realized⟩ := realize_guarded_step program choice move
    obtain ⟨n, hn, further⟩ := ih
    have size := (BinaryWord.decrement_some (transition_decompose choice move).2).1
    rw [size] at hn
    refine ⟨m + n, ?_, append_run realized further⟩
    simpa only [Nat.succ_mul, Nat.add_comm (finishCost a.fuel.length)] using Nat.add_le_add hm hn

private theorem stopped (c : Cfg Γ Λ σ) (h : c.l = none) (choice : Option Choice) :
    step program choice c = none := by
  obtain ⟨l, _, _⟩ := c
  cases h
  rfl

private theorem stopped_endpoint {a b : Cfg Γ Λ σ} {t : Nat} (run : Run (step program) a t b)
    (halt : a.l = none) : a = b := by
  cases run with
  | refl => rfl
  | step choice move tail =>
    have none := stopped (program := program) a halt choice
    rw [move] at none
    cases none

private theorem resume_macro
    (base : TM2.Cfg Γ Λ σ) (fuel : List Bool) {halted : Cfg Γ Λ σ} {time : Nat}
    (tail : Run (step program) (config (some (base.l.elim .finish .borrow)) base.var base.stk fuel []) time halted)
    (stop : halted.l = none) :
    ∃ rest, Run (step program) (ready base fuel) rest halted := by
  cases lbl : base.l with
  | some l =>
    refine ⟨time, ?_⟩
    simpa only [ready, lbl, Option.map_some, Option.elim_some] using tail
  | none =>
    have uniform : UniformRun (step program) (config (some (base.l.elim .finish .borrow)) base.var base.stk fuel [])
        1 (ready base fuel) := by
      refine .step (fun choice => ?_) (.refl _)
      simp [ready, lbl, config, step, instructions, TM2.step, TM2.stepAux]
    obtain ⟨rest, _, next⟩ := UniformRun.drop_prefix uniform tail (stopped _ stop)
    exact ⟨rest, next⟩

private theorem rejecting_endpoint {a b : Cfg Γ Λ σ} {t : Nat} (run : Run (step program) a t b)
    (halt : a.l = none) (rejects : a.var.rejected = true) (valid : b.var.rejected = false) : False := by
  rw [stopped_endpoint run halt] at rejects
  simp [valid] at rejects

private theorem realized_sound_at_value (program : Choice → Λ → TM2.Stmt Γ Λ σ) (value : Nat)
    (a : Configuration (TM2.Cfg Γ Λ σ)) (hvalue : BinaryWord.littleValue a.fuel = value)
    {finish : Cfg Γ Λ σ} {time : Nat} (run : Run (step program) (ready a.state a.fuel) time finish)
    (halt : finish.l = none) (valid : finish.var.rejected = false) :
    ∃ b ticks, Run (transition (fun c => TM2.step (program c))) a ticks b ∧
      b.state.l = none ∧ finish = ready b.state b.fuel := by
  induction value using Nat.strong_induction_on generalizing a finish time with
  | h value ih =>
    obtain ⟨⟨label, r, base⟩, fuel⟩ := a
    cases label with
    | none =>
      have done : (ready (⟨none, r, base⟩ : TM2.Cfg Γ Λ σ) fuel).l = none := rfl
      exact ⟨_, 0, .refl _, rfl, (stopped_endpoint run done).symm⟩
    | some l =>
      cases nextFuel : BinaryWord.decrement fuel with
      | none =>
        have scans := borrow_exhausted (program := program) l r base fuel 0 nextFuel
        obtain ⟨rest, _, stoppedRun⟩ := UniformRun.drop_prefix scans run (stopped _ halt)
        exact False.elim (rejecting_endpoint stoppedRun rfl rfl valid)
      | some remainder =>
        obtain ⟨_, _, scans⟩ := borrow_success (program := program) l r base fuel remainder 0 nextFuel
        obtain ⟨rest, _, arrives⟩ := UniformRun.drop_prefix scans run (stopped _ halt)
        cases arrives with
        | refl => cases halt
        | @step a result finished rest chosen move tail =>
          cases chosen with
          | none =>
            have bad : step program none (config (some (.execute l)) r base remainder []) =
                some (config none r base remainder [] true) := rfl
            have eq : result = config none r base remainder [] true := Option.some.inj (move.symm.trans bad)
            subst result
            exact False.elim (rejecting_endpoint tail rfl rfl valid)
          | some choice =>
            let next := TM2.stepAux (program choice l) r base
            have actual := execute_step program choice l r base remainder next rfl
            have landing : result = config (some (next.l.elim .finish .borrow)) next.var next.stk remainder [] :=
              Option.some.inj (move.symm.trans actual)
            subst result
            obtain ⟨rest', remainderRun⟩ := resume_macro next remainder tail halt
            have less : BinaryWord.littleValue remainder < value := by
              have h := (BinaryWord.decrement_some nextFuel).2
              change BinaryWord.littleValue fuel = value at hvalue
              omega
            obtain ⟨endState, ticks, traced, finalLabel, finalEq⟩ :=
              ih (BinaryWord.littleValue remainder) less ⟨next, remainder⟩ rfl remainderRun halt valid
            refine ⟨endState, ticks + 1, .step choice (b := ⟨next, remainder⟩) ?_ traced, finalLabel, finalEq⟩
            simp [transition, nextFuel]
            rfl

/-- The physical machine spends fuel at every macro step, including on
arbitrary choice paths. An exhausted or invalid choice never accepts. -/
theorem realized_sound (program : Choice → Λ → TM2.Stmt Γ Λ σ) (a : Configuration (TM2.Cfg Γ Λ σ))
    {finish : Cfg Γ Λ σ} {time : Nat} (run : Run (step program) (ready a.state a.fuel) time finish)
    (halt : finish.l = none) (valid : finish.var.rejected = false) :
    ∃ b ticks, Run (transition (fun c => TM2.step (program c))) a ticks b ∧
      b.state.l = none ∧ finish = ready b.state b.fuel :=
  realized_sound_at_value program _ a rfl run halt valid

end NPOracle.ClockedTM2Budget.Machine
