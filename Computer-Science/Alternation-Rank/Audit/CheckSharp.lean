import Theoretical.Hierarchy.Advice.CountDigit
import Theoretical.Hierarchy.Advice.CountReplayTime

namespace NPOracle.CheckSharp

open Turing ThresholdEncoding

private def inverted : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

private def word (n k : Nat) := (List.range n).reverse.map k.testBit

private def identityMachine : BitOracleTime.Machine where
  base := {
    K := Unit
    Γ := fun _ => Bool
    Λ := Unit
    σ := Unit
    k₀ := ()
    k₁ := ()
    main := ()
    initialState := ()
    m := fun _ => .halt }
  inputAlphabet := inverted
  outputAlphabet := inverted
  queryStack := ()
  queryAlphabet := Equiv.refl Bool
  calls := fun _ => false
  resume := fun _ _ => .halt

private def execute (m : BitOracleTime.Machine) (oracle : List Bool → Bool) :
    Nat → m.base.Cfg → Option (List Bool)
  | 0, c => if c.l.isNone then some ((c.stk m.base.k₁).map m.outputAlphabet) else none
  | k+1, c => if c.l.isNone then some ((c.stk m.base.k₁).map m.outputAlphabet)
    else (m.step oracle c).bind (execute m oracle k)

private def checkDigit (n k i : Nat) : Bool :=
  let m := CountDigit.machine identityMachine
  let w := unary i ++ word n k
  execute m (fun _ => false) (i+1+1+(n+1+(i+1)))
    (initList m.base (w.map m.inputAlphabet.symm)) == some [k.testBit i]

/-- Both calls overwrite the input stack. An ordinary transition separates them. -/
private def twice : BitValueOracleTime.Machine where
  K := Unit
  Γ := fun _ => Bool
  Λ := Option Bool
  σ := Unit
  k₀ := ()
  k₁ := ()
  main := some false
  initialState := ()
  m := fun _ => .goto fun _ => some true
  inputAlphabet := inverted
  outputAlphabet := inverted
  queryStack := ()
  queryAlphabet := inverted
  replyStack := ()
  replyAlphabet := inverted
  calls := Option.isSome
  resume := fun l => if l == some false then .goto fun _ => none else .halt

private def value (seed width : Nat) (q : List Bool) :=
  (q.foldl (fun n b => 3*n+b.toNat) seed) % (2^width)

private def answer (seed width : Nat) (q : List Bool) : Bool :=
  match readUnary q.tail with
  | none => false
  | some (i,x) => if q.headD false then decide (i < width) else (value seed width x).testBit i

private def checkTwice (w : List Bool) (seed width : Nat) : Bool :=
  let m := CountReplay.machine twice
  let reply := fun q => encodeNat (value seed width q)
  let u := reply w
  let cost := fun n => 4*n + 4*width + 9
  execute m (answer seed width) (cost w.length + 1 + cost u.length + 1)
    (initList m.base (w.map m.inputAlphabet.symm)) == some (reply u)

#eval show IO Unit from do
  let mut digits := 0
  let mut repeated := 0
  for n in List.range 8 do
    for k in List.range (2^n) do
      for i in List.range (n+3) do
        unless checkDigit n k i do
          throw (IO.userError s!"digit error for {k} in width {n}, index {i}")
        digits := digits + 1
      for width in List.range 7 do
        for seed in [0,1,3,13] do
          unless checkTwice (word n k) seed width do
            throw (IO.userError s!"replay error for {word n k}, width {width}, seed {seed}")
          repeated := repeated + 1
  IO.println s!"{digits} digit selections and {repeated} adaptive pairs of shared-stack calls passed."

end NPOracle.CheckSharp
