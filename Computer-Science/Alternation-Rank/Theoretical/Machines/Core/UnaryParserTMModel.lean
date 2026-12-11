import Theoretical.Rank.RankParserWorkModel
import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.ThresholdEncoding

open Turing

/-- Pop a unary field from stack zero and accumulate its true bits on
stack one. A false bit terminates successfully and an empty stack rejects. -/
def unaryParserTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ =>
    .pop false (fun _ token => token)
      (.branch (· == some true) (.push true (fun _ => true) (.goto fun _ => ())) .halt)

def unaryParserConfig (label : Option Unit) (token : Option Bool)
    (input count : List Bool) : unaryParserTM.Cfg :=
  ⟨label, token, fun k => cond k count input⟩

def unaryParserFinal (bits : List Bool) (already : Nat) : unaryParserTM.Cfg :=
  match readUnary bits with
  | none => unaryParserConfig none none [] (List.replicate (already + bits.length) true)
  | some (n, tail) => unaryParserConfig none (some false) tail (List.replicate (already + n) true)

def unaryParserResult (cfg : unaryParserTM.Cfg) : Option (Nat × List Bool) :=
  match (show Option Bool from cfg.var) with
  | some false => some ((cfg.stk true).length, cfg.stk false)
  | _ => none

/-- Select a bit by consuming a unary index on stack one. The selected bit
is returned in finite control, and an exhausted input returns `none`. -/
def bitLookupTM : FinTM2 :=
  { unaryParserTM with
    m := fun _ =>
      .pop true (fun _ token => token)
        (.branch (fun token => (show Option Bool from token) == some true)
          (.pop false (fun token _ => token) (.goto fun _ => ()))
          (.peek false (fun _ token => token) .halt)) }

def bitLookupFinal (bits : List Bool) (index : Nat) : bitLookupTM.Cfg :=
  unaryParserConfig none bits[index]? (bits.drop index) []

end NPOracle.ThresholdEncoding
