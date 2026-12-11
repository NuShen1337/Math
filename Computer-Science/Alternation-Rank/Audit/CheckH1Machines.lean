import Theoretical.Machines.SAT.SATRowFeedTM
import Theoretical.Machines.SAT.SATReportFrameTM
import Theoretical.Machines.SAT.SATRefuteLocateTMStep

import Theoretical.Machines.SAT.SATSelectBundleTM
import Theoretical.Hierarchy.Advice.ThreeBlockTime
import Theoretical.Machines.Core.FixedFramedPartTotal
import Paper.Transcript
import Theoretical.Machines.BitOracle.BitOracleReplayTM
import Theoretical.Machines.BitOracle.BitOracleCount

/- Run with lake env lean scripts/CheckH1Machines.lean. -/
namespace NPOracle.CheckH1Machines

def followMachine {α : Type} (step : α → Option α) : Nat → α → Option α
  | 0, state => if (step state).isNone then some state else none
  | fuel + 1, state => match step state with
    | none => some state
    | some next => followMachine step fuel next

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [false :: w, true :: w]

def through (n : Nat) := (List.range (n+1)).flatMap words

def feedMatches (r a : List Bool) : Bool :=
  let rs := [false,true,true]
  let xs := [true,false]
  let start := SATRowFeedTM.start (r ++ rs) (a ++ xs) 3 r.length a.length
  match followMachine SATRowFeedTM.machine.step (SATRowFeedTM.loadTime r.length a.length) start with
  | none => false
  | some state =>
    let c : SATRowFeedTM.Cfg := state
    c.l.isNone && c.var == some true && c.stk .coins == rs && c.stk .answers == xs &&
      c.stk .random == r && c.stk .trace == a && c.stk .copies == [(),()] &&
      (c.stk .scratch).isEmpty && (c.stk .coinWidth).isEmpty && (c.stk .answerWidth).isEmpty

def reportMatches (w r a : List Bool) : Bool :=
  let rs := [false,true,true]
  let xs := [true,false]
  let start := SATReportFrameTM.start w (r ++ rs) (a ++ xs) r.length a.length
  match followMachine SATReportFrameTM.machine.step (SATReportFrameTM.timeBound w.length r.length a.length) start with
  | none => false
  | some state =>
    let c : SATReportFrameTM.Cfg := state
    c.l.isNone && c.stk .word == w && c.stk .coins == rs && c.stk .answers == xs &&
      c.stk .code == SATQueryCertificate.frame (SATQueryCertificate.frame w r) a &&
      c.stk .coinWidth == List.replicate r.length () && c.stk .calls == List.replicate a.length () &&
      (c.stk .reversed).isEmpty && (c.stk .innerWidth).isEmpty && (c.stk .outerWidth).isEmpty

def locateMatches (r a : List Bool) (row pos : Nat) : Bool :=
  let coins := [r, r.map Bool.not, r.reverse]
  let answers := [a.reverse, a, a.map Bool.not]
  let start := SATRefuteLocateTM.start coins.flatten answers.flatten r.length a.length (row * a.length + pos)
  match followMachine SATRefuteLocateTM.machine.step (SATRefuteLocateTM.timeBound 3 r.length a.length) start with
  | none => false
  | some state =>
    let c : SATRefuteLocateTM.Cfg := state
    c.l.isNone && c.var == (answers[row]?).bind (fun t => t[pos]?) &&
      c.stk .random == coins[row]?.getD [] && c.stk .history == (answers[row]?.getD []).take pos &&
      c.stk .answers == answers.flatten.drop (row * a.length + pos + 1) &&
      c.stk .coins == coins.flatten.drop ((row+1) * r.length) && (c.stk .reversed).isEmpty &&
      (c.stk .index).isEmpty && (c.stk .scratch).isEmpty

def rows (n : Nat) (w : List Bool) : List (List Bool) :=
  (List.range n).map fun i =>
    match i % 4 with
    | 0 => w
    | 1 => w.map Bool.not
    | 2 => w.reverse
    | _ => w.reverse.map Bool.not

def matchesRows (mask r a w : List Bool) : Bool :=
  let n := mask.length
  let shifts := rows n (r.reverse.map Bool.not)
  let traces := rows n a
  let yes := rows n w.reverse
  let t : SATSelectBundleTM.Tables := ⟨shifts.flatten,traces.flatten,yes.flatten,r.length,a.length,w.length⟩
  let j := (mask.findIdx? id).getD 0
  let clock := FirstSetBitTM.timeBound n + n * (2 * r.length + 3) + 1 +
    n * (2 * a.length + 3) + 1 + n * (2 * w.length + 3) + 1 + 2 * (r.length + 1) + 1
  match followMachine SATSelectBundleTM.machine.step clock (SATSelectBundleTM.start mask r t) with
  | none => false
  | some state =>
    let c : SATSelectBundleTM.Cfg := state
    c.l.isNone && c.stk (.inr (some .output)) == List.zipWith xor r (shifts[j]?.getD []) &&
      c.stk (.inl (.trace,.output)) == traces[j]?.getD [] &&
      c.stk (.inl (.yes,.output)) == yes[j]?.getD [] &&
      c.stk (.inl (.shift,.source)) == (shifts.drop (j+1)).flatten &&
      c.stk (.inl (.trace,.source)) == (traces.drop (j+1)).flatten &&
      c.stk (.inl (.yes,.source)) == (yes.drop (j+1)).flatten &&
      (c.stk (.inl (.shift,.index))).isEmpty && (c.stk (.inl (.trace,.index))).isEmpty &&
      (c.stk (.inl (.yes,.index))).isEmpty && (c.stk (.inr (some .tape))).isEmpty

def checkCases (label : String) (expected : Nat) (results : List Bool) : IO Unit := do
  let passed := results.count true
  unless results.length == expected && passed == expected do
    throw <| IO.userError s!"{label} passed {passed} of {results.length} cases, expected {expected}"
  IO.println s!"{label} passed all {passed} cases"

#eval checkCases "row input" 961 <| (through 4).flatMap fun r => (through 4).map (feedMatches r)

#eval checkCases "output framing" 3375 <| (through 3).flatMap fun w => (through 3).flatMap fun r => (through 3).map (reportMatches w r)

#eval checkCases "refutation index" 4410 <| (through 3).flatMap fun r => (through 4).flatMap fun a =>
    (List.range 3).flatMap fun row => (List.range a.length).map (locateMatches r a row)

#eval checkCases "table selection" 10290 <| ((through 4).drop 1).flatMap fun m =>
    (through 2).flatMap fun r => (through 2).flatMap fun a => (through 2).map (matchesRows m r a)

section Replay

open Turing BitOracleReplayTM

def flipAlphabet : Bool ≃ Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

/-- The ordinary first step ignores its reply. The first oracle call may
halt early. Only a YES reply issues the second query. All stacks use the
complemented alphabet, and the input and query stack coincide. -/
def probe : BitOracleTime.Machine where
  base := {
    K := Bool
    Γ := fun _ => Bool
    Λ := Option Bool
    σ := Unit
    k₀ := false
    k₁ := true
    main := none
    initialState := ()
    m := fun _ => .push false (fun _ => true) (.goto fun _ => some false)
  }
  inputAlphabet := flipAlphabet
  outputAlphabet := flipAlphabet
  queryStack := false
  queryAlphabet := flipAlphabet
  calls := Option.isSome
  resume := fun l b =>
    if l == some false && b then .push false (fun _ => false) (.goto fun _ => some true)
    else .push true (fun _ => !b) .halt

def replayMatches (mode : Bool) (bits expected : List Bool) : Bool :=
  let m := machine probe mode
  let pre := lead bits.length
  let bound := pre + 1 + 2 * (bits.length + pre * StackRunSize.machineBound m + 1)
  match followMachine m.step bound (ready probe .header bits 0 []) with
  | none => false
  | some state =>
    let c : Cfg probe := state
    c.l.isNone && c.stk (.inr .output) == expected

def probeMatches (word replies : List Bool) : Bool :=
  let bits := SATQueryCertificate.frame word replies
  let first := replies[1]?.getD false
  let q := if replies.isEmpty then word else if first then true :: false :: word else false :: word
  replayMatches false bits q && replayMatches true bits [first && replies[2]?.getD false]

#eval checkCases "adaptive replay (both modes)" 465 <|
  (through 3).flatMap fun w => (through 4).map (probeMatches w)

#eval checkCases "missing separator and truncated frames (both modes)" 263 <|
  ((List.range 8).map (fun n => List.replicate n true) ++
    (through 7).map (fun w => List.replicate (w.length+1) true ++ false :: w)).map fun bits =>
      replayMatches false bits [] && replayMatches true bits []

end Replay

section Repetition

open Turing BitOracleTime BitOracleReplay BitOracleRepeat RawSATBatch Polynomial

def probeState (l : Option (Option Bool)) (q output : List Bool) : probe.base.Cfg :=
  ⟨l,(),fun k : Bool => if k then output else q⟩

def probeQueries (O : List Bool → Bool) (input : List Bool) :=
  (false::input) :: (if O (false::input) then [true::false::input] else [])

def probeResult (O : List Bool → Bool) (input : List Bool) :=
  O (false::input) && O (true::false::input)

local macro "check_probe" : tactic =>
  `(tactic| (refine congrArg some (congrArg (TM2.Cfg.mk _ ()) ?_)
             funext k; change Bool at k; cases k <;> rfl))

private theorem probe_reports (O : List Bool → Bool) (input : List Bool) :
    Reports probe O input 3 (probeQueries O input) (probeResult O input) := by
  let raw := input.map Bool.not
  let a := probeState (some none) raw []
  let b := probeState (some (some false)) (true::raw) []
  let c := probeState (some (some true)) (false::true::raw) []
  have start : initial probe input = a := by
    refine congrArg (TM2.Cfg.mk _ ()) ?_
    funext k; change Bool at k; cases k <;> rfl
  have q1 : ((true::raw).map flipAlphabet) = false::input := by
    simp [raw,flipAlphabet,List.map_map,Function.comp_def]
  have q2 : ((false::true::raw).map flipAlphabet) = true::false::input := by rw [List.map_cons,q1]; rfl
  have first : TraceWithin (probe.step O) probe.queryAt (initial probe input) b 1 [] := by
    rw [start]
    refine trace_single (ask := probe.queryAt) ?_
    check_probe
  have read1 : probe.queryAt b = some (false::input) := congrArg some q1
  by_cases branch : O (false::input) = true
  · have next : probe.step O b = some c := by
      have yes : O ((true::raw).map flipAlphabet) = true := by rw [q1,branch]
      change some (TM2.stepAux (probe.resume (some false) (O ((true::raw).map flipAlphabet))) b.var b.stk) = _
      rw [yes]; check_probe
    let d := probeState none (false::true::raw) [!O (true::false::input)]
    have last : probe.step O c = some d := by
      change some (TM2.stepAux (probe.resume (some true) (O ((false::true::raw).map flipAlphabet))) c.var c.stk) = _
      rw [q2]; check_probe
    have read2 : probe.queryAt c = some (true::false::input) := congrArg some q2
    have trace := (first.follow (trace_single next)).follow (trace_single last)
    rw [read1,read2] at trace
    refine ⟨d,?_,rfl,?_⟩
    · rw [probeQueries,ite_eq_left branch]; exact trace
    · change [!!O (true::false::input)] = _
      simp [probeResult,branch]
  · let d := probeState none (true::raw) [true]
    have last : probe.step O b = some d := by
      have no : O ((true::raw).map flipAlphabet) = false := by rw [q1]; exact Bool.eq_false_iff.mpr branch
      change some (TM2.stepAux (probe.resume (some false) (O ((true::raw).map flipAlphabet))) b.var b.stk) = _
      rw [no]; check_probe
    have trace := first.follow (trace_single last)
    rw [read1] at trace
    refine ⟨d,?_,rfl,?_⟩
    · rw [probeQueries,ite_eq_right branch]; exact trace.widen (by decide)
    · change [false] = _
      simp [probeResult,Bool.eq_false_iff.mpr branch]

/-- Each repetition can stop after its first query. No dummy query is
present in the actual trace, including the zero-copy case. -/
example (O : List Bool → Bool) (p r : Polynomial Nat) (word : List Bool)
    (tape : Transcript (r.eval word.length * p.eval word.length)) :
    let query := fun t : Transcript (p.eval word.length) => probeQueries O (beforeInput word t)
    let result := fun t : Transcript (p.eval word.length) => probeResult O (beforeInput word t)
    Reports (BitOracleRepeat.machine probe p r) O (beforeInput word tape)
      ((BitOracleRepeat.clock probe p r (C 3)).eval word.length)
      ((List.finRange (r.eval word.length)).flatMap fun i => query (splitTapes tape i))
      (majorityVote result (splitTapes tape)) := by
  intro query result
  refine run_tape_trace probe p r O (C 3) word result query ?_ tape
  intro t; rw [eval_C]; exact probe_reports O _

/-- Three of the eight equally likely child tapes are bad. Check all
512 triples against the actual majority machine for both truth values. -/
def checkVoteBoundary (truth : Bool) : IO Unit := do
  let mut wrong := 0
  let mut samples := 0
  for raw in words 9 do
    let tape : Transcript (3*3) := fun i => raw[i.val]?.getD false
    let bad := fun s : Transcript 3 => BitOracleCount.decode (List.ofFn s) < 3
    let out := fun s : Transcript 3 => if bad s then !truth else truth
    let ts := splitTapes tape
    let votes := List.ofFn fun i => out (ts i)
    let start := UnframedMajorityTM.config (some .scan) false votes.reverse [] [] []
    let some state := followMachine UnframedMajorityTM.machine.step 8 start
      | throw <| IO.userError "three-vote clock expired"
    let c : UnframedMajorityTM.Cfg := state
    let actual := majorityVote out ts
    unless c.l.isNone && c.stk .answer == [actual] do
      throw <| IO.userError "three-vote output mismatch"
    samples := samples + 1
    if actual != truth then wrong := wrong + 1
  unless samples == 512 && wrong == 162 do
    throw <| IO.userError s!"unexpected error count {wrong}/{samples}"
  IO.println s!"three votes for {truth} passed all {samples} cases with {wrong} wrong majorities"

#eval checkVoteBoundary false
#eval checkVoteBoundary true

/-- An outer query that is the random tape itself. The inner machine
gets exactly the same number of coins, regardless of extra reserved bits. -/
example (p : Polynomial Nat) (word : List Bool) (tape : Transcript (p.eval word.length))
    (coins : Transcript (p.eval word.length)) (rest : List Bool) :
    let G := FixedFramedPartTM.generator false 0
    let bits := beforeInput word tape ++ (List.ofFn coins ++ rest)
    Nonempty (TM2OutputsInTime (RandomQuery.clean G p X) bits
      (some (SATQueryCertificate.frame (List.ofFn tape) (List.ofFn coins)))
      ((RandomQuery.clock G p X).eval bits.length)) := by
  let G := FixedFramedPartTM.generator false 0
  have eq : G.generate (beforeInput word tape) = List.ofFn tape := by
    have h := FixedFramedPartTM.selected_part false word [] (List.ofFn tape)
    rw [List.append_nil] at h
    exact h
  have h := RandomQuery.clean_frame G p X word tape (List.ofFn coins) rest
    (by rw [eq, eval_X, List.length_ofFn, List.length_ofFn])
  dsimp only at h
  rw [eq] at h
  exact h

end Repetition

open SATQueryCertificate AdaptiveSATBlocks ThreeBlockTime Polynomial

/-- With no random bits, a single SAT query and a transducer returning
the only reply, both prefixes must decide the very same generated SAT instance. -/
example (G : Generator) :
    let L := fun word => RawSATBatch.answerBit (G.query (frame word []) [])
    Defines true L ∧ Defines false L := by
  classical
  apply generated_containment
  refine ⟨G,FixedFramedPartTM.generator false 0,0,C 1,fun word => ?_⟩
  let s := uniformLayout G 0 (C 1) word.length
  have calls : s.calls = 1 := by simp [s, uniformLayout]
  have coins : s.coins = 0 := by simp [s, uniformLayout]
  let i : Fin s.calls := ⟨0, by omega⟩
  refine ⟨fun _ a => a i,?_,?_⟩
  · intro tape a
    let inner := frame word (tapeWord tape)
    have selected := FixedFramedPartTM.selected_part false inner [] (List.ofFn a)
    rw [List.append_nil] at selected
    have singleton : List.ofFn a = [a i] := by
      apply List.ext_getElem
      · rw [List.length_ofFn]
        exact calls
      · intro j hj hk
        have zero : j = 0 := by simpa using hk
        subst j
        rw [List.getElem_ofFn]
        rfl
    exact selected.trans singleton
  · have correct (tape : Tape s.coins) :
        (run (fun j past => CircuitSATGeneratorTM.SAT (uniformQuery G 0 (C 1) word tape j past))) i =
          RawSATBatch.answerBit (G.query (frame word []) []) := by
      have empty : tapeWord tape = [] := List.length_eq_zero_iff.mp (by simp [tapeWord,coins])
      apply Bool.eq_iff_iff.mpr
      rw [run_spec]
      simp only [uniformQuery, empty, RawSATBatch.answerBit, decide_eq_true_eq]
      rfl
    simp only [eventCount, correct, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty,
      Nat.mul_zero, Nat.zero_le]

end NPOracle.CheckH1Machines
