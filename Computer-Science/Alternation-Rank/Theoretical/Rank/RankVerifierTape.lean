import Theoretical.Rank.RankVerifierTapeModel
import Theoretical.Rank.RankVerifierTM
import Theoretical.Machines.Core.TimedStackSimulation

namespace NPOracle.RankVerifierTape

open Turing StateTransition TimedStackSimulation

local instance : Inhabited RankVerifierTM.Label := ⟨.reversePacked .toScratch⟩
local instance : Inhabited RankVerifierTM.Register := ⟨.bit none⟩

private theorem univ_supports (q : RankVerifierTM.Code) : TM2.SupportsStmt Finset.univ q := by
  induction q <;> simp_all [TM2.SupportsStmt]

set_option maxRecDepth 2048 in
/-- Only finitely many states of Mathlib's translation are needed. Its
alphabet and register type are finite as well. -/
theorem finite_support : TM1.Supports program support := by
  exact TM2to1.tr_supports (M := RankVerifierTM.instructions) (S := Finset.univ)
    ⟨Finset.mem_univ _, fun l _ => univ_supports (RankVerifierTM.instructions l)⟩

private theorem pack_nonempty (input witness : List Bool) : RankVerifierTM.pack input witness ≠ [] := by
  simp [RankVerifierTM.pack, ThresholdEncoding.unary]

/-- The initial tape's witness track contains the packed bits in the
original order, including the unary length prefix. -/
theorem encode_in_order (input witness : List Bool) :
    (encode input witness).map (fun cell => cell.2 RankVerifierTM.Stack.witness) =
      (RankVerifierTM.pack input witness).map some := by
  unfold encode TM2to1.trInit
  rw [List.reverse_reverse]
  cases bits : RankVerifierTM.pack input witness with
  | nil => exact False.elim (pack_nonempty input witness bits)
  | cons b tail =>
    let track (x : Bool) : (k : RankVerifierTM.Stack) → Option (RankVerifierTM.Alphabet k) :=
      Function.update (fun _ => none) .witness (some x)
    change (List.map (fun cell : Bool × ((k : RankVerifierTM.Stack) → Option (RankVerifierTM.Alphabet k)) =>
      cell.2 .witness) ((true, track b) :: tail.map (fun x => (false, track x)))) = some b :: tail.map some
    simp only [List.map_cons, List.map_map, Function.comp_def, track, Function.update_self]

private theorem initial_related (input witness : List Bool) :
    TM2to1.TrCfg (RankVerifierTM.reverseInitialConfig (RankVerifierTM.pack input witness)) (initial input witness) := by
  let bits := (RankVerifierTM.pack input witness).reverse
  have e : TM2.init (Γ := RankVerifierTM.Alphabet) (Λ := RankVerifierTM.Label) (σ := RankVerifierTM.Register)
      .witness bits = RankVerifierTM.reverseInitialConfig (RankVerifierTM.pack input witness) := by
    unfold TM2.init RankVerifierTM.reverseInitialConfig RankVerifierTM.initialConfig
    congr 1
    funext k
    cases k <;> rfl
  rw [← e]
  exact TM2to1.trCfg_init (Γ := RankVerifierTM.Alphabet) .witness bits

private theorem global_initial_related (input witness : List Bool) :
    TM2to1.TrCfg (RankVerifierTM.reverseGlobalInitialConfig (RankVerifierTM.pack input witness)) (globalInitial input witness) := by
  let _ : Inhabited RankVerifierTM.Label := ⟨.reverseGlobalPacked .toScratch⟩
  let _ : Inhabited Label := ⟨.normal (.reverseGlobalPacked .toScratch)⟩
  let bits := (RankVerifierTM.pack input witness).reverse
  have e : TM2.init (Γ := RankVerifierTM.Alphabet) (Λ := RankVerifierTM.Label) (σ := RankVerifierTM.Register)
      .witness bits = RankVerifierTM.reverseGlobalInitialConfig (RankVerifierTM.pack input witness) := by
    unfold TM2.init RankVerifierTM.reverseGlobalInitialConfig RankVerifierTM.initialConfig
    congr 1
    funext k
    cases k <;> rfl
  rw [← e]
  exact TM2to1.trCfg_init (Γ := RankVerifierTM.Alphabet) .witness bits

private theorem pack_length (input witness : List Bool) :
    (RankVerifierTM.pack input witness).length = 2 * input.length + 1 + witness.length := by
  simp [RankVerifierTM.pack, ThresholdEncoding.unary]; omega

private theorem packed_height (input witness : List Bool) {L : Nat} (length : input.length ≤ L)
    (size : witness.length ≤ L * 2 ^ L) : (RankVerifierTM.pack input witness).length ≤ 2 ^ (10 * L + 29) := by
  let A := 2 ^ L
  have hL : L + 1 ≤ A := Nat.lt_two_pow_self
  have hA : 0 < A := Nat.two_pow_pos _
  have hA2 : A ≤ A ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hA
  have w : witness.length ≤ A ^ 2 := size.trans (by
    rw [pow_two]
    exact Nat.mul_le_mul_right A (by omega))
  calc
    _ ≤ 4 * A ^ 2 := by rw [pack_length]; omega
    _ = 2 ^ (2 * L + 2) := by
      unfold A
      rw [← pow_mul, Nat.mul_comm L 2, pow_add]
      change 4 * 2 ^ (2 * L) = 2 ^ (2 * L) * 4
      exact Nat.mul_comm _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private def depth : Nat := maxStatementDepth RankVerifierTM.instructions
private def constant : Nat := 5 * (depth + 1) ^ 2 + 66

private theorem clock_bound {height L : Nat} (size : height ≤ 2 ^ (10 * L + 29)) :
    simulationClock depth height (2 ^ (10 * L + 33)) ≤ 2 ^ (20 * L + constant) := by
  let time := 2 ^ (10 * L + 33)
  let overhead := 5 * (depth + 1) ^ 2
  have width : height ≤ time := size.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have positive : 0 < time := Nat.two_pow_pos _
  calc
    _ ≤ overhead * time ^ 2 := simulationClock_le width positive
    _ ≤ 2 ^ overhead * time ^ 2 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (overhead + (10 * L + 33) * 2) := by simp only [time, ← pow_mul, ← pow_add]
    _ = _ := by rw [show overhead + (10 * L + 33) * 2 = 20 * L + constant by
      dsimp only [constant, overhead]; omega]

private theorem simulate_checked {word : List Bool} {start entry c : RankVerifierTM.Cfg} {a : Cfg} {L steps : Nat}
    (related : TM2to1.TrCfg start a) (heights : ∀ k, (start.stk k).length ≤ word.length)
    (hPack : word.length ≤ 2 ^ (10 * L + 29)) (hGuard : steps ≤ 2 ^ (10 * L + 30))
    (before : EvalsToInTime (TM2.step RankVerifierTM.instructions) start (some entry) (3 * word.length + 3))
    (after : EvalsToInTime (TM2.step RankVerifierTM.instructions) entry (some c) steps)
    (halt : TM2.step RankVerifierTM.instructions c = none) :
    ∃ b, Nonempty (EvalsToInTime (TM1.step program) a (some b) (2 ^ (20 * L + constant))) ∧
      TM1.step program b = none ∧ accepted b = RankVerifierTM.accepted c := by
  let time := 2 ^ (10 * L + 33)
  have all := EvalsToInTime.trans _ _ _ _ _ _ before after
  have bound : steps + (3 * word.length + 3) ≤ time := by
    have hpos : 0 < (2 : Nat) ^ (10 * L + 30) := Nat.two_pow_pos _
    have hPack' := hPack.trans (Nat.pow_le_pow_right (by decide) (show 10 * L + 29 ≤ 10 * L + 30 by omega))
    dsimp only [time]
    rw [show 10 * L + 33 = (10 * L + 30) + 3 by omega, pow_add]
    change _ ≤ 2 ^ (10 * L + 30) * 8
    omega
  have run : EvalsToInTime (TM2.step RankVerifierTM.instructions) start (some c) time :=
    ⟨all.toEvalsTo, all.steps_le_m.trans bound⟩
  obtain ⟨b, related, ⟨sim⟩⟩ := simulate_run RankVerifierTM.instructions related heights run
  have hLabel : b.l = c.l.map .normal := by cases related; rfl
  have hReg : b.var = c.var := by cases related; rfl
  have cHalt : c.l = none := by
    cases c with
    | mk l r t => cases l with | none => rfl | some l => cases halt
  refine ⟨b, ⟨⟨sim.toEvalsTo, sim.steps_le_m.trans (clock_bound hPack)⟩⟩, ?_, ?_⟩
  · have bHalt : b.l = none := by rw [hLabel, cHalt]; rfl
    obtain ⟨l, r, tape⟩ := b
    change l = none at bHalt
    subst l
    rfl
  · let answer : RankVerifierTM.Register → Bool := fun r => match r with | .result ok => ok | _ => false
    change answer b.var = answer c.var
    exact congrArg answer hReg

private theorem verifier_timed (input witness : List Bool) (size : witness.length ≤ input.length * 2 ^ input.length) :
    ∃ b, Nonempty (EvalsToInTime (TM1.step program) (initial input witness) (some b) (2 ^ (20 * input.length + constant))) ∧
      TM1.step program b = none ∧ accepted b = ActualRankEncoding.checkEncoding input witness := by
  let packed := RankVerifierTM.pack input witness
  obtain ⟨before⟩ := RankVerifierTM.run_reverse_input packed
  obtain ⟨c, ⟨after⟩, halt, eq⟩ := RankVerifierTM.run_verifier input witness
  have heights (k : RankVerifierTM.Stack) : ((RankVerifierTM.reverseInitialConfig packed).stk k).length ≤ packed.length := by
    cases k <;> simp [RankVerifierTM.reverseInitialConfig, RankVerifierTM.initialConfig]
  have guard := (RankVerifierTM.timeBound_exp size).trans (Nat.pow_le_pow_right (by decide)
    (show 10 * input.length + 29 ≤ 10 * input.length + 30 by omega))
  obtain ⟨b, run, stop, answer⟩ := simulate_checked (initial_related input witness) heights
    (packed_height input witness le_rfl size) guard before after halt
  exact ⟨b, run, stop, answer.trans eq⟩

/-- One finite single-tape machine verifies every certificate within the
rank language's length bound, with a single-exponential clock. -/
theorem single_tape_verifier : ∃ C : Nat, ∀ input witness : List Bool, witness.length ≤ input.length * 2 ^ input.length →
    ∃ b, Nonempty (EvalsToInTime (TM1.step program) (initial input witness) (some b) (2 ^ (20 * input.length + C))) ∧
      TM1.step program b = none ∧ accepted b = ActualRankEncoding.checkEncoding input witness :=
  ⟨constant, verifier_timed⟩

/-- The encoded rank threshold language has a bounded-witness
characterization on the ordinary single-tape machine. -/
theorem language_single_tape : ∃ C : Nat, ∀ input : List Bool, ActualRankEncoding.Language input ↔
    ∃ witness b, witness.length ≤ input.length * 2 ^ input.length ∧
      Nonempty (EvalsToInTime (TM1.step program) (initial input witness) (some b) (2 ^ (20 * input.length + C))) ∧
      TM1.step program b = none ∧ accepted b = true := by
  refine ⟨constant, fun input => ?_⟩
  rw [← ActualRankEncoding.checkEncoding_iff]
  constructor
  · rintro ⟨witness, size, truth⟩
    obtain ⟨b, run, halt, eq⟩ := verifier_timed input witness size
    exact ⟨witness, b, size, run, halt, eq.trans truth⟩
  · rintro ⟨witness, b, size, ⟨run⟩, halt, yes⟩
    obtain ⟨c, ⟨sim⟩, stop, eq⟩ := verifier_timed input witness size
    have hb : b ∈ StateTransition.eval (TM1.step program) (initial input witness) :=
      StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ run.toEvalsTo, halt⟩
    have hc : c ∈ StateTransition.eval (TM1.step program) (initial input witness) :=
      StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ sim.toEvalsTo, stop⟩
    exact ⟨witness, size, eq.symm.trans (Part.mem_unique hb hc ▸ yes)⟩

private theorem global_verifier_timed (input witness : List Bool)
    (size : witness.length ≤ GlobalRankEncoding.lengthBound input.length * 2 ^ GlobalRankEncoding.lengthBound input.length) :
    ∃ b, Nonempty (EvalsToInTime (TM1.step program) (globalInitial input witness) (some b)
        (2 ^ (100 * input.length + constant))) ∧
      TM1.step program b = none ∧ accepted b = GlobalRankEncoding.checkEncoding input witness := by
  let packed := RankVerifierTM.pack input witness
  let L := GlobalRankEncoding.lengthBound input.length
  obtain ⟨before⟩ := RankVerifierTM.run_reverse_global_input packed
  obtain ⟨c, ⟨after⟩, halt, eq⟩ := RankVerifierTM.run_global_verifier input witness
  have heights (k : RankVerifierTM.Stack) :
      ((RankVerifierTM.reverseGlobalInitialConfig packed).stk k).length ≤ packed.length := by
    cases k <;> simp [RankVerifierTM.reverseGlobalInitialConfig, RankVerifierTM.initialConfig]
  have length : input.length ≤ L := by unfold L GlobalRankEncoding.lengthBound; omega
  have guard := RankVerifierTM.globalTimeBound_exp (GlobalRankEncoding.expand_length input) size
  have guard' : RankVerifierTM.globalTimeBound input.length (GlobalRankEncoding.expand input).length witness.length ≤
      2 ^ (10 * L + 30) := by
    rw [show 10 * L = 50 * input.length by unfold L GlobalRankEncoding.lengthBound; omega]
    exact guard
  obtain ⟨b, run, stop, answer⟩ := simulate_checked (global_initial_related input witness) heights
    (packed_height input witness length size) guard' before after halt
  refine ⟨b, ?_, stop, answer.trans eq⟩
  rw [show 100 * input.length = 20 * L by unfold L GlobalRankEncoding.lengthBound; omega]
  exact run

/-- The original global rank language uses the same finite single-tape
program, with the expansion entry selected at initialization. -/
theorem global_single_tape_verifier : ∃ C : Nat, ∀ input witness : List Bool,
    witness.length ≤ GlobalRankEncoding.lengthBound input.length * 2 ^ GlobalRankEncoding.lengthBound input.length →
      ∃ b, Nonempty (EvalsToInTime (TM1.step program) (globalInitial input witness) (some b)
          (2 ^ (100 * input.length + C))) ∧
        TM1.step program b = none ∧ accepted b = GlobalRankEncoding.checkEncoding input witness :=
  ⟨constant, global_verifier_timed⟩

theorem global_language_single_tape : ∃ C : Nat, ∀ input : List Bool, GlobalRankEncoding.Language input ↔
    ∃ witness b, witness.length ≤ GlobalRankEncoding.lengthBound input.length * 2 ^ GlobalRankEncoding.lengthBound input.length ∧
      Nonempty (EvalsToInTime (TM1.step program) (globalInitial input witness) (some b) (2 ^ (100 * input.length + C))) ∧
      TM1.step program b = none ∧ accepted b = true := by
  refine ⟨constant, fun input => ?_⟩
  rw [← GlobalRankEncoding.expand_correct]
  constructor
  · intro mem
    obtain ⟨witness, size, checks⟩ := (ActualRankEncoding.checkEncoding_iff _).mpr mem
    have length := GlobalRankEncoding.expand_length input
    have small := size.trans (Nat.mul_le_mul length (Nat.pow_le_pow_right (by decide) length))
    obtain ⟨b, run, halt, eq⟩ := global_verifier_timed input witness small
    rw [GlobalRankEncoding.check_expand] at checks
    exact ⟨witness, b, small, run, halt, eq.trans checks⟩
  · rintro ⟨witness, b, size, ⟨run⟩, halt, yes⟩
    obtain ⟨c, ⟨sim⟩, stop, eq⟩ := global_verifier_timed input witness size
    have hb : b ∈ StateTransition.eval (TM1.step program) (globalInitial input witness) :=
      StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ run.toEvalsTo, halt⟩
    have hc : c ∈ StateTransition.eval (TM1.step program) (globalInitial input witness) :=
      StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ sim.toEvalsTo, stop⟩
    apply ActualRankEncoding.checkEncoding_sound (witness := witness)
    rw [GlobalRankEncoding.check_expand, ← eq, ← Part.mem_unique hb hc]
    exact yes

/-- The determinism argument also applies to witnesses beyond the
short certificate bound. The enlarged simulation clock is used only to
identify the terminal state of an independently supplied run. -/
private theorem arbitrary_witness_answer {word : List Bool} {start entry c : RankVerifierTM.Cfg}
    {a b : Cfg} {steps clock : Nat}
    (related : TM2to1.TrCfg start a) (heights : ∀ k, (start.stk k).length ≤ word.length)
    (before : EvalsToInTime (TM2.step RankVerifierTM.instructions) start (some entry) (3 * word.length + 3))
    (after : EvalsToInTime (TM2.step RankVerifierTM.instructions) entry (some c) steps)
    (halt : TM2.step RankVerifierTM.instructions c = none)
    (run : EvalsToInTime (TM1.step program) a (some b) clock) (stop : TM1.step program b = none) :
    accepted b = RankVerifierTM.accepted c := by
  let L := word.length + steps
  have large : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have wordBound : word.length ≤ 2 ^ (10 * L + 29) := calc
    _ ≤ L := by unfold L; omega
    _ ≤ 2 ^ L := large
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have stepBound : steps ≤ 2 ^ (10 * L + 30) := calc
    _ ≤ L := by unfold L; omega
    _ ≤ 2 ^ L := large
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨d, ⟨other⟩, halted, answer⟩ :=
    simulate_checked related heights wordBound stepBound before after halt
  have hb : b ∈ StateTransition.eval (TM1.step program) a :=
    StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ run.toEvalsTo, stop⟩
  have hd : d ∈ StateTransition.eval (TM1.step program) a :=
    StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ other.toEvalsTo, halted⟩
  exact (congrArg accepted (Part.mem_unique hb hd)).trans answer

private theorem witness_fits_clock (n exponent : Nat) (h : 2 * n ≤ exponent) :
    n * 2 ^ n ≤ 2 ^ exponent := by
  calc
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (2 * n) := by rw [Nat.two_mul, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

/-- One exponential budget covers both guesses and verifier steps in the
actual rank language. An overlong witness cannot create a new acceptance. -/
theorem language_exponential_clock : ∃ C : Nat, ∀ input : List Bool, ActualRankEncoding.Language input ↔
    ∃ witness b, witness.length ≤ 2 ^ (20 * input.length + C) ∧
      Nonempty (EvalsToInTime (TM1.step program) (initial input witness) (some b) (2 ^ (20 * input.length + C))) ∧
      TM1.step program b = none ∧ accepted b = true := by
  obtain ⟨C, original⟩ := language_single_tape
  refine ⟨C, fun input => ⟨?_, ?_⟩⟩
  · intro yes
    obtain ⟨witness, b, size, run, stop, ok⟩ := (original input).mp yes
    exact ⟨witness, b, size.trans (witness_fits_clock _ _ (by omega)), run, stop, ok⟩
  · rintro ⟨witness, b, _, ⟨run⟩, stop, yes⟩
    let word := RankVerifierTM.pack input witness
    obtain ⟨before⟩ := RankVerifierTM.run_reverse_input word
    obtain ⟨c, ⟨after⟩, halt, eq⟩ := RankVerifierTM.run_verifier input witness
    have heights (k : RankVerifierTM.Stack) :
        ((RankVerifierTM.reverseInitialConfig word).stk k).length ≤ word.length := by
      cases k <;> simp [RankVerifierTM.reverseInitialConfig, RankVerifierTM.initialConfig]
    have same := arbitrary_witness_answer (initial_related input witness) heights before after halt run stop
    exact ActualRankEncoding.checkEncoding_sound (eq.symm.trans (same.symm.trans yes))

theorem global_language_exponential_clock : ∃ C : Nat, ∀ input : List Bool, GlobalRankEncoding.Language input ↔
    ∃ witness b, witness.length ≤ 2 ^ (100 * input.length + C) ∧
      Nonempty (EvalsToInTime (TM1.step program) (globalInitial input witness) (some b)
        (2 ^ (100 * input.length + C))) ∧ TM1.step program b = none ∧ accepted b = true := by
  obtain ⟨C, original⟩ := global_language_single_tape
  refine ⟨C, fun input => ⟨?_, ?_⟩⟩
  · intro yes
    obtain ⟨witness, b, size, run, stop, ok⟩ := (original input).mp yes
    have clock : 2 * GlobalRankEncoding.lengthBound input.length ≤ 100 * input.length + C := by
      unfold GlobalRankEncoding.lengthBound
      omega
    exact ⟨witness, b, size.trans (witness_fits_clock _ _ clock), run, stop, ok⟩
  · rintro ⟨witness, b, _, ⟨run⟩, stop, yes⟩
    let word := RankVerifierTM.pack input witness
    obtain ⟨before⟩ := RankVerifierTM.run_reverse_global_input word
    obtain ⟨c, ⟨after⟩, halt, eq⟩ := RankVerifierTM.run_global_verifier input witness
    have heights (k : RankVerifierTM.Stack) :
        ((RankVerifierTM.reverseGlobalInitialConfig word).stk k).length ≤ word.length := by
      cases k <;> simp [RankVerifierTM.reverseGlobalInitialConfig, RankVerifierTM.initialConfig]
    have same := arbitrary_witness_answer (global_initial_related input witness) heights before after halt run stop
    apply (GlobalRankEncoding.expand_correct input).mp
    apply ActualRankEncoding.checkEncoding_sound (witness := witness)
    rw [GlobalRankEncoding.check_expand, ← eq, ← same]
    exact yes

end NPOracle.RankVerifierTape
