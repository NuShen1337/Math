import Theoretical.Machines.Core.VerifierModel
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.SignedHistoryCompareTM

open Turing

inductive Lane where
  | left | right | positive | negative
  deriving DecidableEq

instance : Fintype Lane := Fintype.ofList [.left,.right,.positive,.negative] (by intro k; cases k <;> simp)

abbrev Stack := Bool × Lane
abbrev Alphabet (_ : Stack) := Bool

inductive Label where
  | scan | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.scan,.restore] (by intro k; cases k <;> simp)

structure Register where
  okay : Bool := true
  left : Option Bool := none
  right : Option Bool := none
  positive : Option Bool := none
  negative : Option Bool := none
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def coord (p q pos neg : Bool) : Bool :=
  CertificateVerifier.implies pos (CertificateVerifier.implies p q) &&
  CertificateVerifier.implies neg (CertificateVerifier.implies q p)

def popAll (scratch : Bool) (body : Code) : Code :=
  .pop (scratch,.left) (fun r b => {r with left := b})
    (.pop (scratch,.right) (fun r b => {r with right := b})
      (.pop (scratch,.positive) (fun r b => {r with positive := b})
        (.pop (scratch,.negative) (fun r b => {r with negative := b}) body)))

def pushAll (scratch : Bool) (body : Code) : Code :=
  .push (scratch,.left) (fun r => r.left.getD false)
    (.push (scratch,.right) (fun r => r.right.getD false)
      (.push (scratch,.positive) (fun r => r.positive.getD false)
        (.push (scratch,.negative) (fun r => r.negative.getD false) body)))

def jump (l : Label) : Code := .load (fun r => {okay := r.okay}) (.goto fun _ => l)
def halt : Code := .load (fun r => {okay := r.okay}) .halt
def reject : Code := .load (fun _ => {okay := false}) .halt

def goodCoordinate (r : Register) : Bool :=
  coord (r.left.getD false) (r.right.getD false) (r.positive.getD false) (r.negative.getD false)

def instructions : Label → Code
  | .scan => popAll false
      (.branch (fun r => r.left.isSome && r.right.isSome && r.positive.isSome && r.negative.isSome)
        (pushAll true (.load (fun r => {okay := r.okay && goodCoordinate r}) (.goto fun _ => .scan)))
        (.branch (fun r => r.left.isNone && r.right.isNone && r.positive.isNone && r.negative.isNone)
          (jump .restore) reject))
  | .restore => popAll true (.branch (fun r => r.left.isSome) (pushAll false (jump .restore)) halt)

def machine : FinTM2 where
  K := Stack
  k₀ := (false,.left)
  k₁ := (false,.left)
  Γ := Alphabet
  Λ := Label
  main := .scan
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Row where
  left : Bool
  right : Bool
  positive : Bool
  negative : Bool

def plate (rows : List Row) (k : Lane) : List Bool :=
  match k with
  | .left => rows.map Row.left
  | .right => rows.map Row.right
  | .positive => rows.map Row.positive
  | .negative => rows.map Row.negative

def config (l : Option Label) (okay : Bool) (current seen : List Row) : Cfg :=
  ⟨l,{okay},fun | (false,k) => plate current k | (true,k) => plate seen k⟩

def start (rows : List Row) : Cfg := config (some .scan) true rows []

def final (rows : List Row) : Cfg :=
  config none (rows.all fun r => coord r.left r.right r.positive r.negative) rows []

def historyRows {n : Nat} (S : CertificateVerifier.Signs n) (i : Fin n) (p q : History i) : List Row :=
  (List.finRange i.val).map fun j => ⟨p j,q j,S.positive i j,S.negative i j⟩

end NPOracle.SignedHistoryCompareTM
