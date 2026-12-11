import Theoretical.Hierarchy.Toda.TodaSharpEquality

namespace NPOracle.CheckTodaVote

open TodaVote TodaExistential.Timed.CountAccess Turing ThresholdEncoding

private def digits (n v : Nat) : Transcript n := fun i => v.testBit i.val

private def evaluator (m b table : Nat) (r : Transcript b) (x : Transcript m) :=
  let value := fun (xs : List Bool) => xs.foldr (fun t v => 2*v+t.toNat) 0
  table.testBit (value (List.ofFn r)*2^m + value (List.ofFn x))

private def voteCount (m b table : Nat) : Nat :=
  ((List.range (2^width m b)).filter fun k =>
    let (r,s) := layout m b (digits _ k)
    let rows := List.finRange (2*b+1)
    rows.all (fun i => legal (s i)) &&
      decide (b+1 ≤ (rows.filter (fun i => hit (evaluator m b table r) (s i))).length)).length

private def direct (m b table : Nat) : Nat :=
  ((List.range (2^b)).filter fun r =>
    ((List.range (2^m)).filter fun x => table.testBit (r*2^m+x)).length % 2 == 1).length

private def marks : FinTM2 where
  K := Unit
  Γ := fun _ => Bool
  Λ := Unit
  σ := Unit
  k₀ := ()
  k₁ := ()
  main := ()
  initialState := ()
  m := fun _ => .halt

private def inverted : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

private def execute (M : BitValueOracleTime.Machine) (O : List Bool → List Bool) :
    Nat → M.Config → List (List Bool) → Option (List Bool × List (List Bool))
  | 0, c, qs => if c.l.isNone then some ((c.stk M.k₁).map M.outputAlphabet,qs) else none
  | k+1, c, qs => (M.step O c).bind (fun d => execute M O k d (qs ++ (asked M c).toList))

private def test (b n : Nat) : Bool :=
  let w := List.ofFn (digits b (n+13))
  let M := Output.machine marks inverted
  let xs := encodeNat n
  let O := fun q => if q == w then xs else []
  let fuel := 1+1+(xs.length+1+(b+1))
  let y := n % 2^(b+1)
  let expected := if b == 0 then y == 1 else decide (2^(b-1) ≤ y)
  execute M O fuel (initList M.toFinTM2 (w.map M.inputAlphabet.symm)) [] ==
    some ([expected],[w])

#eval show IO Unit from do
  let mut num := 0
  for b in [0,1] do
    for m in [0,1] do
      for table in List.range (2^(2^b*2^m)) do
        let actual := voteCount m b table
        unless actual % 2^(b+1) == direct m b table do
          throw (IO.userError s!"residue mismatch on {b}, {m}, table {table}")
        num := num + 1
  IO.println s!"Exhausted all witnesses for {num} truth tables, including empty blocks."
  let mut casesChecked := 0
  for b in List.range 10 do
    for n in List.range 2048 do
      unless test b n do
        throw (IO.userError s!"incorrect answer, query log or clock for {b}, {n}")
      casesChecked := casesChecked + 1
  IO.println s!"{casesChecked} exact one-query machine runs matched both the log and the output."

end NPOracle.CheckTodaVote
