import Theoretical.Rank.RankNondeterministicModel
import Theoretical.Rank.RankVerifierTM

namespace NPOracle.RankNondeterministic

open Turing StateTransition
open RankVerifierTM (Alphabet Register Stack Tapes)

private inductive Prefix (global : Bool) : Cfg → Nat → Cfg → Prop where
  | refl (a : Cfg) : Prefix global a 0 a
  | head {a b c : Cfg} {time : Nat} (move : ∀ choice, step global choice a = some b)
      (tail : Prefix global b time c) : Prefix global a (time + 1) c

private theorem Run.trans {global : Bool} {a b c : Cfg} {first last : Nat}
    (segment : Run global a first b) (suffix : Run global b last c) :
    Run global a (first + last) c := by
  induction segment with
  | refl => simpa using suffix
  | head choice move _ ih =>
      simpa only [Nat.add_right_comm] using Run.head choice move (ih suffix)

private theorem Prefix.run {global : Bool} {a b : Cfg} {time : Nat}
    (segment : Prefix global a time b) : Run global a time b := by
  induction segment with
  | refl => exact .refl _
  | head move _ ih => exact .head none (move none) ih

private theorem Prefix.suffix {global : Bool} {a b c : Cfg} {first total : Nat}
    (segment : Prefix global a first b) (exec : Run global a total c) (halt : c.l = none) :
    ∃ last, Run global b last c := by
  induction segment generalizing total with
  | refl => exact ⟨_, exec⟩
  | head move _ ih =>
      cases exec with
      | refl =>
          obtain ⟨l, regs, cells⟩ := c
          simp only at halt
          subst l
          have h := move none
          contradiction
      | head choice next tail =>
          have same := Option.some.inj ((move choice).symm.trans next)
          cases same
          exact ih tail

private def tapes (input rev witness : List Bool) (size : Nat) : Tapes
  | .source => input
  | .reversedInput => rev
  | .witness => witness
  | .scratchWidth => List.replicate size ()
  | _ => []

private def frame (label : Label) (input rev witness : List Bool) (size : Nat) : Cfg :=
  ⟨some label, .bit none, tapes input rev witness size⟩

private theorem initial_eq (input : List Bool) :
    initial input = frame .scan input [] [] 0 := by
  unfold initial frame
  congr 1
  funext s
  cases s <;> rfl

private theorem scan_prefix (global : Bool) (input rev : List Bool) (size : Nat) :
    Prefix global (frame .scan input rev [] size) (input.length + 1)
      (frame .guess [] (input.reverse ++ rev) [] (size + input.length)) := by
  induction input generalizing rev size with
  | nil =>
      refine .head (fun choice => ?_) (.refl _)
      unfold step frame instructions readBit jump
      simp only [TM2.step, TM2.stepAux, tapes, List.head?_nil, List.tail_nil,
        Option.map_none, RankVerifierTM.getBit, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero, Option.some.injEq]
      congr 1
      funext s
      cases s <;> simp [tapes, Function.update]
  | cons b rest ih =>
      have h : Prefix global (frame .scan rest (b :: rev) [] (size + 1)) (rest.length + 1)
          (frame .guess [] (rest.reverse ++ b :: rev) [] (size + 1 + rest.length)) :=
        ih _ _
      have move (choice : Option Bool) :
          step global choice (frame .scan (b :: rest) rev [] size) =
            some (frame .scan rest (b :: rev) [] (size + 1)) := by
        unfold step frame instructions readBit jump
        simp only [TM2.step, TM2.stepAux, tapes, List.head?_cons, List.tail_cons,
          Option.map_some, RankVerifierTM.getBit, Option.isSome_some, Bool.cond_true, Option.getD_some,
          Option.some.injEq]
        congr 1
        funext s
        cases s <;> simp [tapes, Function.update, List.replicate_succ]
      simpa [List.reverse_cons, List.append_assoc, Nat.add_right_comm size 1, Nat.add_assoc] using Prefix.head move h

private theorem restore_prefix (global : Bool) (rev witness : List Bool) (size : Nat) :
    Prefix global (frame .restore [] rev witness size) (rev.length + 1)
      (frame .writeSize [] [] (false :: rev.reverse ++ witness) size) := by
  induction rev generalizing witness with
  | nil =>
      refine .head (fun choice => ?_) (.refl _)
      unfold step frame instructions readBit jump
      simp only [TM2.step, TM2.stepAux, tapes, List.head?_nil, List.tail_nil, Option.map_none,
        RankVerifierTM.getBit, Option.isSome_none, Bool.cond_false, List.reverse_nil,
        Option.some.injEq]
      congr 1
      funext s
      cases s <;> simp [tapes, Function.update]
  | cons b rest ih =>
      have move (choice : Option Bool) :
          step global choice (frame .restore [] (b :: rest) witness size) =
            some (frame .restore [] rest (b :: witness) size) := by
        unfold step frame instructions readBit jump
        simp only [TM2.step, TM2.stepAux, tapes, List.head?_cons, List.tail_cons, Option.map_some,
          RankVerifierTM.getBit, Option.isSome_some, Bool.cond_true, Option.getD_some, Option.some.injEq]
        congr 1
        funext s
        cases s <;> simp [tapes, Function.update]
      simpa [List.reverse_cons, List.append_assoc] using Prefix.head move (ih (b :: witness))

private theorem size_prefix (global : Bool) (size : Nat) (witness : List Bool) :
    Prefix global (frame .writeSize [] [] witness size) (size + 1)
      (frame (.verify (startLabel global)) [] [] (List.replicate size true ++ witness) 0) := by
  induction size generalizing witness with
  | zero =>
      refine .head (fun choice => ?_) (.refl _)
      unfold step frame instructions readBit jump
      simp only [TM2.step, TM2.stepAux, tapes, List.replicate_zero, List.head?_nil, List.tail_nil,
        Option.map_none, RankVerifierTM.getBit, Option.isSome_none, Bool.cond_false,
        List.nil_append, Option.some.injEq]
      congr 1
      funext s
      cases s <;> simp [tapes, Function.update]
  | succ n ih =>
      have move (choice : Option Bool) :
          step global choice (frame .writeSize [] [] witness (n + 1)) =
            some (frame .writeSize [] [] (true :: witness) n) := by
        unfold step frame instructions readBit jump
        simp only [TM2.step, TM2.stepAux, tapes, List.replicate_succ, List.head?_cons, List.tail_cons,
          Option.map_some, RankVerifierTM.getBit, Option.isSome_some, Bool.cond_true, Option.some.injEq]
        congr 1
        funext s
        cases s <;> simp [tapes, Function.update]
      simpa [List.replicate_succ', List.append_assoc] using Prefix.head move (ih (true :: witness))

private theorem choose (global : Bool) (rev witness : List Bool) (size : Nat) (b : Bool) :
    step global (some b) (frame .guess [] rev witness size) =
      some (frame .guess [] rev (b :: witness) size) := by
  unfold step frame instructions jump
  simp only [TM2.step, TM2.stepAux, tapes, Option.some.injEq]
  congr 1
  funext s
  cases s <;> simp [tapes, Function.update]

private theorem stop_guess (global : Bool) (rev witness : List Bool) (size : Nat) :
    step global none (frame .guess [] rev witness size) =
      some (frame .restore [] rev witness size) := rfl

private theorem guess_run (global : Bool) (rev bits acc : List Bool) (size : Nat) :
    Run global (frame .guess [] rev acc size) bits.length
      (frame .guess [] rev (bits.reverse ++ acc) size) := by
  induction bits generalizing acc with
  | nil => exact .refl _
  | cons b rest ih =>
      simpa [List.reverse_cons, List.append_assoc] using
        Run.head (some b) (choose global rev acc size b) (ih (b :: acc))

private theorem guess_suffix {global : Bool} {rev witness : List Bool} {size time : Nat} {c : Cfg}
    (run : Run global (frame .guess [] rev witness size) time c) (halt : c.l = none) :
    ∃ produced last, Run global (frame .restore [] rev produced size) last c := by
  generalize eq : frame .guess [] rev witness size = a at run
  induction run generalizing witness with
  | refl => simp [← eq, frame] at halt
  | head choice next tail ih =>
      rw [← eq] at next
      cases choice with
      | none =>
          rw [stop_guess] at next
          cases Option.some.inj next
          exact ⟨_, _, tail⟩
      | some b =>
          rw [choose] at next
          cases Option.some.inj next
          exact ih halt rfl

private def embed (c : RankVerifierTM.Cfg) : Cfg :=
  ⟨c.l.map Label.verify, c.var, c.stk⟩

private def nativeStart (global : Bool) (input witness : List Bool) : RankVerifierTM.Cfg :=
  ⟨some (startLabel global), .bit none, tapes [] [] (RankVerifierTM.pack input witness) 0⟩

private abbrev nativeStep := TM2.step RankVerifierTM.instructions

private theorem nativeStart_actual (input witness : List Bool) :
    nativeStart false input witness = initList RankVerifierTM.machine (RankVerifierTM.pack input witness) := by
  unfold nativeStart initList
  congr 1
  funext s
  cases s <;> rfl

private theorem nativeStart_global (input witness : List Bool) :
    nativeStart true input witness = initList RankVerifierTM.globalMachine (RankVerifierTM.pack input witness) := by
  unfold nativeStart initList
  congr 1
  funext s
  cases s <;> rfl

private theorem lift_aux (code : RankVerifierTM.Code) (reg : Register) (stack : Tapes) :
    TM2.stepAux (lift code) reg stack = embed (TM2.stepAux code reg stack) := by
  induction code generalizing reg stack <;> simp_all [lift, TM2.stepAux, embed]
  case branch f _ _ ih₁ ih₂ => cases f reg <;> simp_all

private theorem step_embed (global : Bool) (choice : Option Bool) (c : RankVerifierTM.Cfg) :
    step global choice (embed c) = (nativeStep c).map embed := by
  rcases c with ⟨l, reg, stack⟩
  cases l <;> simp [step, embed, TM2.step, instructions, lift_aux]

private theorem lift_run {global : Bool} {a b : RankVerifierTM.Cfg} (time : Nat)
    (exec : (flip Option.bind nativeStep)^[time] (some a) = some b) :
    Run global (embed a) time (embed b) := by
  induction time generalizing a with
  | zero =>
      have same : a = b := Option.some.inj exec
      subst b
      exact .refl _
  | succ time ih =>
      rw [Function.iterate_succ_apply] at exec
      change (flip Option.bind nativeStep)^[time] (nativeStep a) = some b at exec
      cases move : nativeStep a with
      | none =>
          rw [move, Function.iterate_fixed (show flip Option.bind nativeStep none = none from rfl)] at exec
          contradiction
      | some c =>
          rw [move] at exec
          exact .head none (by rw [step_embed, move]; rfl) (ih exec)

private theorem unlift_run {global : Bool} {a : RankVerifierTM.Cfg} {b : Cfg} {time : Nat}
    (run : Run global (embed a) time b) :
    ∃ c, b = embed c ∧ StateTransition.Reaches nativeStep a c := by
  generalize eq : embed a = start at run
  induction run generalizing a with
  | refl => exact ⟨a, eq.symm, Relation.ReflTransGen.refl⟩
  | head choice move tail ih =>
      rw [← eq] at move
      rw [step_embed] at move
      cases next : nativeStep a with
      | none => simp [next] at move
      | some c =>
          have same : embed c = _ := Option.some.inj (by simpa only [next, Option.map_some] using move)
          cases same
          obtain ⟨d, finish, after⟩ := ih (a := c) rfl
          exact ⟨d, finish, after.head (by simp [next])⟩

private theorem packed_frame (global : Bool) (input witness : List Bool) :
    frame (.verify (startLabel global)) [] [] (List.replicate input.length true ++ (false :: input ++ witness)) 0 =
      embed (nativeStart global input witness) := by
  simp [frame, embed, nativeStart, RankVerifierTM.pack, ThresholdEncoding.unary, List.append_assoc]

private theorem feed_run (global : Bool) (input witness : List Bool) :
    Run global (initial input) (3 * input.length + witness.length + 4) (embed (nativeStart global input witness)) := by
  have scan := (scan_prefix global input [] 0).run
  simp only [List.append_nil, Nat.zero_add, ← initial_eq] at scan
  have chooseBits := guess_run global input.reverse witness.reverse [] input.length
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at chooseBits
  have stop := Run.head none (stop_guess global input.reverse witness input.length) (Run.refl _)
  have restore := (restore_prefix global input.reverse witness input.length).run
  simp only [List.reverse_reverse, List.length_reverse] at restore
  have count := (size_prefix global input.length (false :: input ++ witness)).run
  rw [packed_frame] at count
  convert (((scan.trans chooseBits).trans stop).trans restore).trans count using 1
  omega

private theorem feed_suffix {global : Bool} {input : List Bool} {time : Nat} {c : Cfg}
    (exec : Run global (initial input) time c) (halt : c.l = none) :
    ∃ w final, c = embed final ∧ StateTransition.Reaches nativeStep (nativeStart global input w) final := by
  have scan := scan_prefix global input [] 0
  simp only [List.append_nil, Nat.zero_add, ← initial_eq] at scan
  obtain ⟨_, guess⟩ := scan.suffix exec halt
  obtain ⟨w, _, restore⟩ := guess_suffix guess halt
  have back := restore_prefix global input.reverse w input.length
  simp only [List.reverse_reverse, List.length_reverse] at back
  obtain ⟨_, count⟩ := back.suffix restore halt
  have pack := size_prefix global input.length (false :: input ++ w)
  rw [packed_frame] at pack
  obtain ⟨_, finish⟩ := pack.suffix count halt
  obtain ⟨final, same, run⟩ := unlift_run finish
  exact ⟨w, final, same, run⟩

private theorem feed_time_le {input witness scale exponent : Nat} (hlen : input ≤ scale)
    (hw : witness ≤ scale * 2 ^ scale) (hexp : 2 * scale + 3 ≤ exponent) :
    3 * input + witness + 4 ≤ 2 ^ exponent := by
  have hscale : scale ≤ 2 ^ scale := Nat.lt_two_pow_self.le
  have hone : 1 ≤ 2 ^ scale := Nat.one_le_pow _ _ (by decide)
  have scaleClock : 2 ^ scale ≤ 2 ^ (2 * scale) := Nat.pow_le_pow_right (by decide) (by omega)
  have guessClock : witness ≤ 2 ^ (2 * scale) := by
    rw [Nat.two_mul, pow_add]
    exact hw.trans (Nat.mul_le_mul_right _ hscale)
  refine (show 3 * input + witness + 4 ≤ 2 ^ (2 * scale + 3) by rw [pow_add]; norm_num; omega)
    |>.trans (Nat.pow_le_pow_right (by decide) hexp)

private theorem add_clock {a b exponent : Nat} (ha : a ≤ 2 ^ exponent) (hb : b ≤ 2 ^ exponent) :
    a + b ≤ 2 ^ (exponent + 1) := by
  rw [pow_succ]
  omega

private theorem accepting_run {global : Bool} {input witness : List Bool}
    {c : RankVerifierTM.Cfg} {clock : Nat}
    (path : EvalsToInTime nativeStep (nativeStart global input witness) (some c) clock)
    (halt : nativeStep c = none) (accept : RankVerifierTM.accepted c = true)
    (exponent : Nat) (total : 3 * input.length + witness.length + 4 + clock ≤ 2 ^ exponent) :
    AcceptsWithin global input (2 ^ exponent) := by
  have run := (feed_run global input witness).trans (lift_run path.steps path.evals_in_steps)
  refine ⟨embed c, _, run, ?_, ?_, accept⟩
  · exact (Nat.add_le_add_left path.steps_le_m _).trans total
  · rcases c with ⟨l, reg, stack⟩
    cases l <;> simp_all [embed, TM2.step]

private theorem same_terminal {a b c : RankVerifierTM.Cfg}
    (reached : StateTransition.Reaches nativeStep a b) (halt : (embed b).l = none)
    (clock : Nat) (checked : EvalsToInTime nativeStep a (some c) clock) (stopped : nativeStep c = none) :
    b = c := by
  have stop : nativeStep b = none := by
    rcases b with ⟨l, reg, stack⟩
    cases l <;> simp_all [embed, TM2.step]
  exact Part.mem_unique (mem_eval.mpr ⟨reached, stop⟩)
    (mem_eval.mpr ⟨reaches_of_evalsTo _ checked.toEvalsTo, stopped⟩)

/-- An ordinary binary input starts a clocked nondeterministic stack machine
for the actual-rank threshold language. Each selected witness bit costs a
step. The checker receives the original input and guessed witness internally. -/
theorem actual_language (input : List Bool) :
    ActualRankEncoding.Language input ↔ AcceptsWithin false input (2 ^ (10 * input.length + 30)) := by
  constructor
  · intro yes
    obtain ⟨witness, c, size, ⟨run⟩, halt, accept⟩ := (RankVerifierTM.language_witness input).mp yes
    rw [← nativeStart_actual] at run
    exact accepting_run run halt accept _ (add_clock (feed_time_le le_rfl size (by omega)) le_rfl)
  · rintro ⟨c, time, exec, _, halt, accept⟩
    obtain ⟨witness, d, same, run⟩ := feed_suffix exec halt
    obtain ⟨e, ⟨checked⟩, stopped, result⟩ := RankVerifierTM.run_verifier input witness
    rw [← nativeStart_actual] at checked
    have eq := same_terminal run (same ▸ halt) _ checked stopped
    apply ActualRankEncoding.checkEncoding_sound (witness := witness)
    rw [← result, ← eq]
    rw [same] at accept
    exact accept

/-- The global-rank verifier starts from the raw unexpanded input on the
same nondeterministic machine with its global entry selected. -/
theorem global_language (input : List Bool) :
    GlobalRankEncoding.Language input ↔ AcceptsWithin true input (2 ^ (50 * input.length + 31)) := by
  constructor
  · intro yes
    obtain ⟨witness, c, size, ⟨run⟩, halt, accept⟩ := (RankVerifierTM.global_language_witness input).mp yes
    rw [← nativeStart_global] at run
    have hin : input.length ≤ GlobalRankEncoding.lengthBound input.length := by
      unfold GlobalRankEncoding.lengthBound
      omega
    have hexp : 2 * GlobalRankEncoding.lengthBound input.length + 3 ≤ 50 * input.length + 30 := by
      unfold GlobalRankEncoding.lengthBound
      omega
    exact accepting_run run halt accept _ (add_clock (feed_time_le hin size hexp) le_rfl)
  · rintro ⟨c, time, exec, _, halt, accept⟩
    obtain ⟨witness, d, same, run⟩ := feed_suffix exec halt
    obtain ⟨e, ⟨checked⟩, stopped, result⟩ := RankVerifierTM.run_global_verifier input witness
    rw [← nativeStart_global] at checked
    have eq := same_terminal run (same ▸ halt) _ checked stopped
    rw [← GlobalRankEncoding.expand_correct]
    apply ActualRankEncoding.checkEncoding_sound (witness := witness)
    rw [GlobalRankEncoding.check_expand, ← result, ← eq]
    rw [same] at accept
    exact accept

end NPOracle.RankNondeterministic
