import Theoretical.Hierarchy.Advice.PrefixRetry
import Theoretical.Machines.BitOracle.BitOracleSequence
import Theoretical.Machines.BitOracle.BitOracleTag
import Theoretical.Hierarchy.Advice.PrefixExtension

/- Run with lake env lean scripts/CheckPrefixSearch.lean. -/
namespace NPOracle.CheckPrefixSearch

open PrefixSearch ThresholdEncoding

private def word (n v : Nat) := (List.range n).map fun i => v.testBit i

/-- One accepted certificate. Bit k of mask flips the answer at the
step with k still-unfilled bits to the left of the proposed zero. -/
private def reply (w cert : List Bool) (mask : Nat) (q : List Bool) : Bool :=
  match readUnary q with
  | none => false
  | some (n,s) =>
    if n != w.length || s.take n != w then false else
    match readUnary (s.drop n) with
    | none => false
    | some (k,t) => xor (cert.drop k == false :: t) (mask.testBit k)

private def search (w cert : List Bool) (mask : Nat) : Bool :=
  let d := PrefixSearch.Task.grow w cert.length []
  let O := reply w cert mask
  let c := d.eval O
  let queries := d.trace O
  let ans := if c == cert then c.head? else none
  c.length == cert.length && queries.length == cert.length &&
    queries.all (fun q => q.length == 2*w.length + 1 + cert.length) &&
    ans == (if mask == 0 then cert.head? else none)

private def run (x : Nat) := if x < 2 then none else some true

private def exhausted (k : Nat) : Nat :=
  ((List.range (6^k)).filter fun r =>
    (retry run k (fun i => r / 6^i.val % 6)).isNone).length

#eval show IO Unit from do
  let mut casesChecked := 0
  for n in List.range 7 do
    for d in List.range (2^n) do
      let w := word n d
      for bit in [false,true] do
        for mask in List.range (2^(n+1)) do
          unless search w (bit :: w) mask do
            throw (IO.userError s!"incorrect prefix result on {w}, answer {bit}, mask {mask}")
          casesChecked := casesChecked + 1
  IO.println s!"{casesChecked} searches checked, including every answer-error pattern up to seven calls"
  for k in List.range 7 do
    unless exhausted k == 2^k do
      throw (IO.userError s!"incorrect exhaustion count after {k} attempts")
  IO.println "Exhaustion counts matched for zero through six independent attempts"

open Turing

private def flipAlphabet : Bool ≃ Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

/-- Query the reversed word with complemented stack symbols, then clear the port. -/
private def firstMachine : BitOracleTime.Machine where
  base := {
    K := Bool
    Γ := fun _ => Bool
    Λ := Option Bool
    σ := Option Bool
    k₀ := false
    k₁ := false
    main := none
    initialState := none
    m := fun l =>
      if l.isNone then
        .pop false (fun _ x => x) (.branch Option.isSome
          (.push true (fun s => !(s.getD false)) (.goto fun _ => none))
          (.goto fun _ => some false))
      else
        .pop true (fun _ x => x) (.branch Option.isSome (.goto fun _ => some true) .halt)
  }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := true
  queryAlphabet := flipAlphabet
  calls := fun l => l == some false
  resume := fun _ b => .push false (fun _ => b) (.goto fun _ => some true)

/-- The second machine uses the same stack for input, query, and output. -/
private def secondMachine : BitOracleTime.Machine where
  base := {
    K := Unit
    Γ := fun _ => Bool
    Λ := Unit
    σ := Unit
    k₀ := ()
    k₁ := ()
    main := ()
    initialState := ()
    m := fun _ => .halt
  }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := ()
  queryAlphabet := Equiv.refl Bool
  calls := fun _ => true
  resume := fun _ b => .pop () (fun _ _ => ()) (.push () (fun _ => b) .halt)

private def follow {α} (δ : α → Option α) : Nat → α → Option α
  | 0, c => some c
  | t+1, c => (δ c).bind (follow δ t)

private def checkSequence (w : List Bool) (O : List Bool → Bool) : Bool :=
  let m := BitOracleSequence.sequence firstMachine secondMachine
  match follow (m.step O) (2*w.length+10) (initList m.base w) with
  | none => false
  | some c => c.l.isNone && (c.stk m.base.k₁).map m.outputAlphabet == [O [O w.reverse]]

#eval show IO Unit from do
  let mut count := 0
  for n in List.range 8 do
    for d in List.range (2^n) do
      let w := word n d
      for t in List.range 8 do
        let O := fun (q : List Bool) => t.testBit (if q.isEmpty then 0 else
          if q.headD false then 1 else 2)
        unless checkSequence w O do
          throw (IO.userError s!"incorrect oracle handoff on {w}, table {t}")
        count := count + 1
  IO.println s!"{count} shared-port computations halted on time with the expected answer"

private def report (b ok : Bool) := if ok then some b else none

/-- Reduce the record before code generation. The finite-exception
lookup table in the original record is overwritten by the tag program. -/
private def tagMachine : {m : BitOracleTime.Machine // m = BitOracleTag.machine firstMachine report} := by
  dsimp +instances only [BitOracleTag.machine,BitOracleFinite.machine]
  exact ⟨_,rfl⟩

private def tagged (b r : Bool) (w : List Bool) : Bool :=
  let m := tagMachine.val
  let O := fun x => r == (x == w.reverse)
  match follow (m.step O) (2*w.length+5) (initList m.base (b :: w)) with
  | none => false
  | some c => c.l.isNone && (c.stk m.base.k₁).map m.outputAlphabet == (report b r).toList

#eval show IO Unit from do
  let mut count := 0
  for n in List.range 8 do
    for d in List.range (2^n) do
      let w := word n d
      for b in [true,false] do
        for r in [true,false] do
          unless tagged b r w do
            throw (IO.userError s!"answer bit lost on {w}, tag {b}, result {r}")
          count := count + 1
  IO.println s!"{count} tagged runs returned the proposed answer or requested a retry"

private noncomputable def sample : PrefixSearch.Task where
  witness := Polynomial.X
  check w c := c == (w.headD false :: w)

open PrefixSearch.Extension in
private def decode (u : List Bool) : List Bool × List Bool :=
  let q := left u
  let t := right u
  if lead q + 1 + lead q ≤ q.length ∧ lead (right q) < (right q).length ∧
      (right q).length = (left q).length + 1 ∧ lead (right q) ≤ t.length
    then (left q,candidate q t) else ([],[true])

open PrefixSearch.Extension in
example (u : List Bool) : decode u = pair sample false u := by
  simp [decode,pair,good,PrefixSearch.Task.width,sample,fallback]

private def reference (q t : List Bool) : List Bool × List Bool := Id.run do
  let bad := ([],[true])
  let some (n,data) := readUnary q | return bad
  if data.length < n then return bad
  let w := data.take n
  let some (k,s) := readUnary (data.drop n) | return bad
  if k + s.length != n || k > t.length then return bad
  return (w,t.take k ++ false :: s)

#eval show IO Unit from do
  let mut count := 0
  for n in List.range 11 do
    for d in List.range (2^n) do
      let q := word n d
      for k in List.range 5 do
        for v in List.range (2^k) do
          let t := word k v
          let actual := decode (SATQueryCertificate.frame q t)
          unless actual == reference q t do
            throw (IO.userError s!"extension decoding failed on {q}, witness {t}")
          count := count + 1
  IO.println s!"{count} extension inputs matched the separate unary decoder"

end NPOracle.CheckPrefixSearch
