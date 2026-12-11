import Theoretical.Hierarchy.Toda.TodaWitnessModel
import Theoretical.Hierarchy.Toda.TodaGateWriter
import Theoretical.Machines.BitOracle.BitQuerySubstitution
import Theoretical.Hierarchy.Toda.TodaFourPortsModel
import Theoretical.Hierarchy.Toda.TodaRewireModel

/- Run with lake env lean scripts/CheckToda.lean. -/
namespace NPOracle.CheckToda

open TodaExistential BinaryResidue ParityIsolation

private def tapes (n : Nat) : List (Transcript n) :=
  (List.range (2^n)).map fun v i => v.testBit i.val

private def checkExtensions {β : Type} {n : Nat} (C : Network (Fin n) β) (order : Numbering β)
    (f : Transcript n → Bool) : Bool :=
  let valid := C.check.lower
  let report := C.output.lower
  (tapes n).all fun x =>
    let runs := (tapes order.width).filter fun t => valid.eval (Sum.elim x (t ∘ order.index))
    match runs with
    | [t] => report.eval (Sum.elim x (t ∘ order.index)) == f x
    | _ => false

private def votes (r : Nat) : Bool :=
  let order := (Numbering.fin (2 * r + 1)).pair (Numbering.fin (r + 1))
  checkExtensions (Network.votes (r := r) id) order
    (fun x => r < ((List.ofFn x).filter id).length)

private def hashes (n : Nat) (m : Fin (n + 3)) : Bool :=
  let order := (Numbering.fin (n + 1)).pair (Numbering.fin (n + 2))
  (tapes (m.val * (n + 1))).all fun bits =>
    let row (i : Fin m.val) (j : Fin (n + 1)) := fieldBit (bits (finProdFinEquiv (i, j)))
    let tape : Tape n m.val := fun i => (fun j => row i j.castSucc, row i (Fin.last n))
    checkExtensions (Network.hashTest m tape id) order
      (fun x => decide (hashValue tape (assignmentVector x) = 0))

private def closed (b : Bool) : Word.Instance := ⟨.done, .literal b⟩

private def sample : Word.Instance :=
  ⟨.forallBits 1 (.existsBits 1 .done), .agree (.input ⟨0, by decide⟩) (.input ⟨1, by decide⟩)⟩

private def checkQuery (w : List Bool) (expected : Bool) : Bool :=
  match readParityCircuit (Word.reduce 0 w (fun _ : Fin 0 => false)) with
  | none => false
  | some ⟨n, c⟩ => n == 0 && c.eval (fun _ => false) == expected

private def majorityQuery : Bool :=
  let order := (Numbering.fin 3).pair (Numbering.fin 2)
  match readParityCircuit ((Network.votes (α := Fin 2) (r := 1) id).query order) with
  | none => false
  | some ⟨n, c⟩ => n == 8 && ((tapes n).filter c.eval).length == 1

private def checkWords : Bool :=
  checkQuery (Word.encode (closed true)) true &&
  checkQuery (Word.encode (closed false)) false &&
  checkQuery [] false && checkQuery (Word.encode (closed true) ++ [true]) false &&
  ((Word.parse 2 (Word.encode sample)).map Word.encode == some (Word.encode sample)) &&
  (Word.parse 1 (Word.encode sample)).isNone &&
  (Word.parse 2 ((Word.encode sample) ++ [false])).isNone

#eval show IO Unit from do
  unless checkWords do throw (IO.userError "quantifier word roundtrip or rejection failed")
  IO.println "7 closed-word and two-block parsing checks passed"
  unless majorityQuery do throw (IO.userError "majority query count failed")
  IO.println "majority query parsed, exactly 1 of 256 assignments accepts"
  for r in [0, 1] do
    unless votes r do throw (IO.userError s!"vote trace failed at r = {r}")
  IO.println "vote traces unique and correct on all 5 inputs"
  for n in [0, 1] do
    for m in List.finRange (n + 3) do
      unless hashes n m do throw (IO.userError s!"hash trace failed at n = {n}, height = {m.val}")
  IO.println "affine hash traces unique and correct on all 177 input and tape pairs"

open Turing BoundedTM2

private abbrev xorMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop () (fun r _ => r)
    (.pop () (fun _ a => a.getD false)
      (.pop () (fun a b => a ^^ b.getD false) (.push () id .halt)))

private def xorVerifier : Timed.Verifier where
  tm := xorMachine
  input := Equiv.refl Bool
  output := Equiv.refl Bool
  stackEnum := ⟨[()], by intro x; cases x; simp⟩
  labelEnum := ⟨[()], by intro x; cases x; simp⟩
  regEnum := ⟨[false, true], by intro x; cases x <;> simp⟩
  symbolEnum _ := ⟨[false, true], by intro x; cases x <;> simp⟩
  labelEq := inferInstanceAs (DecidableEq Unit)
  regEq := inferInstanceAs (DecidableEq Bool)
  symbolEq _ := inferInstanceAs (DecidableEq Bool)

private def cache {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    (k : Nat) → k ≤ C.gateCount → Array Bool
  | 0, _ => Array.ofFn x
  | k+1, hk =>
    let a := cache C x k (Nat.le_of_succ_le hk)
    a.push ((C.gate ⟨k,hk⟩).eval fun j => a[j.val]?.getD false)

private theorem cache_correct {n : Nat} (C : BooleanCircuit n) (x : Transcript n) (k : Nat)
    (hk : k ≤ C.gateCount) :
    (cache C x k hk).size = n + k ∧
      ∀ j : Fin (n + k), (cache C x k hk)[j.val]?.getD false = C.values x k hk j := by
  induction k with
  | zero =>
    refine ⟨Array.size_ofFn, fun j => ?_⟩
    rw [cache, Array.getElem?_ofFn, dite_eq_left (show j.val < n from j.isLt)]
    rfl
  | succ k ih =>
    obtain ⟨hs, hv⟩ := ih (Nat.le_of_succ_le hk)
    rw [cache, BooleanCircuit.values]
    refine ⟨by rw [Array.size_push, hs, Nat.add_assoc], fun j => ?_⟩
    change Fin (n + k + 1) at j
    induction j using Fin.lastCases with
    | last =>
      erw [Fin.snoc_last, Array.getElem?_push, hs, Fin.val_last, ite_eq_left rfl]
      exact congrArg (C.gate ⟨k, hk⟩).eval (funext hv)
    | cast j =>
      rw [Fin.snoc_castSucc, Array.getElem?_push, hs, Fin.val_castSucc, ite_eq_right (Nat.ne_of_lt j.isLt)]
      exact hv j

private def evalGates {n : Nat} (C : BooleanCircuit n) (x : Transcript n) : Bool :=
  (cache C x C.gateCount le_rfl)[C.output.val]?.getD false

theorem evalGates_correct {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    evalGates C x = C.eval x := (cache_correct C x _ le_rfl).2 C.output

private def clockTest (ticks : Nat) : Bool :=
  let circuit := xorVerifier.circuit [false] 2 ticks
  (tapes 2).all fun x =>
    let goal := x 0 ^^ x 1
    match xorMachine.step (xorVerifier.start [false] x) with
    | some final => final.l.isNone && final.stk () == [goal] && evalGates circuit x == goal
    | none => false

#eval show IO Unit from do
  for ticks in [1, 2, 4] do
    unless clockTest ticks do throw (IO.userError s!"timed predicate failed at {ticks} ticks")
  IO.println "12 TM2 and clock circuit comparisons passed, including early halting"

private def followStream {A : Type} (step : A → Option A) : Nat → A → Option A
  | 0, s => if (step s).isNone then some s else none
  | n+1, s => match step s with
    | none => some s
    | some t => followStream step n t

private def streamMatches (T : BitStream.Table) (rev : Bool) (w : List Bool) : Bool :=
  match followStream (T.machine rev).step (2*w.length+3) (Turing.initList (T.machine rev) w) with
  | none => false
  | some t =>
    let c : T.Cfg := t
    c.l.isNone && c.stk rev == T.apply rev w && (c.stk (!rev)).isEmpty

#eval show IO Unit from do
  for n in List.range 7 do
    for x in tapes n do
      for t in [BitStream.identity, BitStream.countBits, BitStream.untag,
          BitEmit.keepWhen false, BitEmit.keepWhen true] do
        for rev in [false, true] do
          unless streamMatches t rev (List.ofFn x) do
            throw (IO.userError s!"stream failed on {List.ofFn x}, reverse = {rev}")
  IO.println "1270 TM2 stream runs matched the specified bits and cleared the spare stack"

private def skipMatches (w expected : List Bool) : Bool :=
  match followStream BitSkip.machine.step (2*w.length+2) (Turing.initList BitSkip.machine w) with
  | none => false
  | some t =>
    let c : BitSkip.Cfg := t
    c.l.isNone && c.stk false == expected && (c.stk true).isEmpty

private def checkGateCodes (w : List Bool) (n ticks : Nat) : IO Nat := do
  let fixed := Timed.fixedInput w
  let C := xorVerifier.circuit fixed n ticks
  for i in List.finRange C.gateCount do
    unless xorVerifier.gateCode fixed n ticks i.val == ThresholdEncoding.encodeFormula (C.gate i) do
      throw (IO.userError s!"gate {i.val} failed at width = {n}, ticks = {ticks}")
  return C.gateCount

#eval show IO Unit from do
  let mut skips := 0
  for n in List.range 7 do
    unless skipMatches (List.replicate n true) [] do throw (IO.userError "missing separator")
    skips := skips + 1
    for x in tapes n do
      let w := List.ofFn x
      for i in List.range (n+3) do
        unless skipMatches (ThresholdEncoding.unary i ++ w) (w.drop i) do
          throw (IO.userError s!"drop {i} failed on {w}")
        skips := skips + 1
  IO.println s!"{skips} TM2 indexed reads matched, including malformed and out-of-range indices"
  let mut checked := 0
  for w in [[], [true], [false,true]] do
    for n in [0, 2] do
      for ticks in [0, 1, 2] do
        checked := checked + (← checkGateCodes w n ticks)
  IO.println s!"{checked} indexed gate encodings matched the clock circuits bit for bit"

open BitOracleTime BitQuerySubstitution

/-- A true first answer triggers a second call on a longer word.
The input, query, and output all use the same stack. -/
private abbrev adaptive : Machine where
  base := {
    K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Bool, main := false,
    σ := Unit, initialState := (), m := fun _ => .halt }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := ()
  queryAlphabet := Equiv.refl Bool
  calls _ := true
  resume l b := .push () (fun _ => b) (if !l && b then .goto (fun _ => true) else .halt)

/-- Prefix the query by zero, make one call, erase the old word, return
the bit, and reset the register. -/
private abbrev tagged : Machine where
  base := {
    K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 4, main := 0,
    σ := Bool, initialState := false,
    m := fun l => if l == 0 then .push () (fun _ => false) (.goto fun _ => 1)
      else .pop () (fun _ x => x.isSome)
        (.branch id (.goto fun _ => l) (.push () (fun _ => l == 3) .halt)) }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := ()
  queryAlphabet := Equiv.refl Bool
  calls l := l == 1
  resume _ b := .goto fun _ => if b then 3 else 2

private def logRun (M : Machine) (O : List Bool → Bool) :
    Nat → M.base.Cfg → Option (List (List Bool) × List Bool)
  | fuel,c =>
    match M.step O c with
    | none => some ([],(c.stk M.base.k₁).map M.outputAlphabet)
    | some d =>
      match fuel with
      | 0 => none
      | fuel+1 => do
        let (qs,out) ← logRun M O fuel d
        return ((M.queryAt c).toList ++ qs,out)

private def checkSubstitution (w : List Bool) (O : List Bool → Bool) : Bool :=
  let outer := logRun adaptive (fun v => O (false::v)) 2 (BitOracleReplay.initial adaptive w)
  let actual := substitute adaptive tagged
  let inner := logRun actual O (6*w.length + 20) (BitOracleReplay.initial actual w)
  match outer,inner with
  | some (u,b), some (v,c) => c == b && v == u.map (false :: ·)
  | _,_ => false

#eval show IO Unit from do
  for n in List.range 7 do
    for x in tapes n do
      for O in [(fun _ => true), (fun _ => false), (fun w : List Bool => w.length % 2 == 1),
          (fun w => w[1]?.getD false)] do
        unless checkSubstitution (List.ofFn x) O do
          throw (IO.userError s!"adaptive replacement failed on {List.ofFn x}")
  IO.println "508 adaptive replacements matched the whole output and the ordered query trace"

private abbrev four : ThreeBlockTime.Verifier where
  tm := {
    K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Unit, main := (),
    σ := Unit, initialState := (), m := fun _ => .halt }
  port := id
  distinct := Function.injective_id
  binary _ := rfl
  output := rfl
  load := ThreeBlockTime.strings
  reads _ _ _ _ _ := rfl
  blank _ _ _ _ k h := False.elim (h ⟨k,rfl⟩)

private def checkPorts (w a b c : List Bool) : Bool :=
  let m := Timed.Ports.machine four
  let raw := Timed.Ports.pack w a b c
  match followStream m.step (w.length + a.length + b.length + c.length + 6) (initList m raw) with
  | none => false
  | some d =>
    d.stk none == [] && d.stk (some 0) == w && d.stk (some 1) == a &&
      d.stk (some 2) == b && d.stk (some 3) == c

private def checkRewire (n : Nat) (suffix : List Bool) : Bool :=
  let p : UnboundedFormula Nat := .both (.neg (.input n))
    (.any (fun i : Fin 3 => .either (.literal (i.val == 2)) (.input (n+i.val))))
  let g := fun i => if i % 2 == 0 then 0 else i*3 + 1
  Emit.Rewire.run g .tag (Emit.code id p ++ suffix) ==
    Emit.code g p ++ Emit.Rewire.run g .tag suffix

#eval show IO Unit from do
  let words := (List.range 3).flatMap fun n => (tapes n).map List.ofFn
  for w in words do
    for a in words do
      for b in words do
        for c in words do
          unless checkPorts w a b c do
            throw (IO.userError s!"port load mismatch on {w}, {a}, {b}, {c}")
  IO.println s!"{words.length^4} four-port transfers matched all four words"
  let tails := (List.range 8).flatMap fun n => (tapes n).map List.ofFn
  for n in List.range 9 do
    for t in tails do
      unless checkRewire n t do
        throw (IO.userError s!"rewiring failed for address {n} with suffix {t}")
  IO.println s!"{9*tails.length} address rewrites matched the formula and residual scan"

end NPOracle.CheckToda
