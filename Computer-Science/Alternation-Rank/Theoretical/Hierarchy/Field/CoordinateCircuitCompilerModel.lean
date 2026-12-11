import Theoretical.Hierarchy.Field.CoordinateSumCheckModel
import Theoretical.Machines.Circuits.BooleanCircuitModel
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle.LocalArithmetization.CoordinateCircuit

abbrev Wire (w gates h : Nat) := Fin (w + (gates + 1) * h)

def witnessWire {w gates h : Nat} (i : Fin w) : Wire w gates h :=
  i.castAdd ((gates + 1) * h)

def productWire {w gates h : Nat} (j : Fin (gates + 1)) (i : Fin h) : Wire w gates h :=
  (finProdFinEquiv (j, i)).natAdd w

def witnessValues {F : Type} [Field F] {w gates h : Nat} (v : Wire w gates h → Bool) : List F :=
  List.ofFn fun i : Fin w => bit (v (witnessWire i))

def productValue {F : Type} {w gates h : Nat} (code : F ≃ (Fin h → Bool))
    (v : Wire w gates h → Bool) (j : Fin (gates + 1)) : F :=
  code.symm (fun i => v (productWire j i))

def tuples {F : Type} (field : List F) : (n : Nat) → List (Fin n → F)
  | 0 => [Fin.elim0]
  | n + 1 => field.flatMap fun x => (tuples field n).map (Fin.cons x)

def anyList {I : Type} (p : List (UnboundedFormula I)) : UnboundedFormula I :=
  .any fun i : Fin p.length => p[i.val]

def codeEquals {F : Type} {w gates h : Nat} (code : F ≃ (Fin h → Bool))
    (j : Fin (gates + 1)) (x : F) : UnboundedFormula (Wire w gates h) :=
  .all fun i => if code x i then .input (productWire j i) else .neg (.input (productWire j i))

/-- The fixed evaluated prefix is encoded as constants. The remaining
input slots come directly from the guessed Boolean suffix. -/
def inputEquals {F : Type} [Field F] [DecidableEq F] {w gates h : Nat}
    (history : List F) (i : Nat) (x : F) : UnboundedFormula (Wire w gates h) :=
  match history[i]? with
  | some a => .literal (decide (a = x))
  | none => if hm : i - history.length < w then
      let atom := UnboundedFormula.input (witnessWire ⟨i - history.length, hm⟩)
      if x = 0 then atom.neg else if x = 1 then atom else .literal false
    else .literal (decide (0 = x))

def rowTerm {F : Type} [Field F] [DecidableEq F] {w gates h : Nat}
    (code : F ≃ (Fin h → Bool)) (history : List F)
    (c : Constraint) (j : Fin gates) (previous : F) (args : Fin c.arity → F) :
    UnboundedFormula (Wire w gates h) :=
  .both (.all fun i => inputEquals history (c.wire i) (args i))
    (.both (codeEquals code j.castSucc previous)
      (codeEquals code j.succ (previous * localExtension c.valid args)))

def rowFormula {F : Type} [Field F] [DecidableEq F] {w gates h : Nat}
    (field : List F) (code : F ≃ (Fin h → Bool)) (history : List F)
    (c : Constraint) (j : Fin gates) : UnboundedFormula (Wire w gates h) :=
  anyList (field.flatMap fun previous =>
    (tuples field c.arity).map fun args => rowTerm code history c j previous args)

def outputFormula {F : Type} [Field F] {w gates h : Nat}
    (field : List F) (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) :
    UnboundedFormula (Wire w gates h) :=
  anyList (field.map fun x => if coord x = 1 then codeEquals code (Fin.last gates) x else .literal false)

/-- Compile a field-coordinate test into a Boolean formula. Auxiliary
variables are exactly the encoded running products of the local gate factors. -/
def compile {F : Type} [Field F] [DecidableEq F] {h : Nat} (w : Nat)
    (field : List F) (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2)
    (cs : List Constraint) (history : List F) : UnboundedFormula (Wire w cs.length h) :=
  .both (codeEquals code 0 1)
    (.both (.all fun j : Fin cs.length => rowFormula field code history cs[j.val] j)
      (outputFormula field code coord))

def compiledCircuit {F : Type} [Field F] [DecidableEq F] {h : Nat} (w : Nat)
    (field : List F) (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2)
    (cs : List Constraint) (history : List F) : BooleanCircuit (w + (cs.length + 1) * h) :=
  BooleanCircuit.ofFormula (compile w field code coord cs history)

def runningProduct {F : Type} [Field F] (cs : List Constraint) (x : List F) (j : Nat) : F :=
  ((cs.take j).map (fun c => gateValue c x)).prod

def productCertificate {F : Type} [Field F] {w h : Nat} (code : F ≃ (Fin h → Bool)) (cs : List Constraint)
    (history : List F) (witness : Fin w → Bool) :
    Fin ((cs.length + 1) * h) → Bool :=
  fun i =>
    let idx := finProdFinEquiv.symm i
    code (runningProduct cs (history ++ List.ofFn (fun j => bit (witness j))) idx.1.val) idx.2

end NPOracle.LocalArithmetization.CoordinateCircuit
