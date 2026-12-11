import Theoretical.Hierarchy.Field.BinaryResidueCheckerModel
import Theoretical.Hierarchy.Field.CompiledCoordinateCheckerModel

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit

def coefficientBit (z : ZMod 2) : Bool := z.val == 1

def coefficientCode : ZMod 2 ≃ Bool where
  toFun := coefficientBit
  invFun := bit (R := ZMod 2)
  left_inv z := by
    have h := ZMod.val_lt z
    have he := ZMod.natCast_zmod_val z
    have hv : z.val = 0 ∨ z.val = 1 := by omega
    rcases hv with hv | hv <;> simpa [coefficientBit, bit, hv] using he
  right_inv b := by cases b <;> decide

def vectorCode (h : Nat) : Coefficients h ≃ (Fin h → Bool) :=
  Equiv.piCongrRight (fun _ => coefficientCode)

def residueCode {h : Nat} {modulus : Coefficients h}
    (e : Coefficients h ≃ Residue modulus) : Residue modulus ≃ (Fin h → Bool) :=
  e.symm.trans (vectorCode h)

def residueInputEquals {w gates h : Nat} (history : List (Coefficients h)) (i : Nat) (x : Coefficients h) :
    UnboundedFormula (Wire w gates h) :=
  match history[i]? with
  | some a => .literal (equalCodes a x)
  | none => if hm : i - history.length < w then
      let atom := UnboundedFormula.input (witnessWire ⟨i - history.length, hm⟩)
      if equalCodes x (fun _ => 0) then atom.neg else if equalCodes x (oneCoeffs h) then atom else .literal false
    else .literal (equalCodes (fun _ => 0) x)

def residueRowTerm {w gates h : Nat} (modulus : Coefficients h) (history : List (Coefficients h))
    (c : Constraint) (j : Fin gates) (prev : Coefficients h) (args : Fin c.arity → Coefficients h) :
    UnboundedFormula (Wire w gates h) :=
  .both (.all fun i => residueInputEquals history (c.wire i) (args i))
    (.both (codeEquals (vectorCode h) j.castSucc prev)
      (codeEquals (vectorCode h) j.succ (multiply modulus prev (localValueCode modulus c.valid args))))

def residueRowFormula {w gates h : Nat} (modulus : Coefficients h) (history : List (Coefficients h))
    (c : Constraint) (j : Fin gates) : UnboundedFormula (Wire w gates h) :=
  anyList ((coefficientVectors h).flatMap fun prev => (tuples (coefficientVectors h) c.arity).map fun args =>
    residueRowTerm modulus history c j prev args)

def residueOutputFormula {w gates h : Nat} (coord : Fin h) : UnboundedFormula (Wire w gates h) :=
  anyList ((coefficientVectors h).map fun x => if coefficientBit (x coord) then
    codeEquals (vectorCode h) (Fin.last gates) x else .literal false)

/-- Compile one field-coordinate query directly from binary coefficients.
The formula uses one register per cumulative gate-product value. -/
def compileResidue {h : Nat} (w : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) : BooleanCircuit (w + (cs.length + 1) * h) :=
  BooleanCircuit.ofFormula (.both (codeEquals (vectorCode h) 0 (oneCoeffs h))
    (.both (.all fun j : Fin cs.length => residueRowFormula modulus history cs[j.val] j) (residueOutputFormula coord)))

/-- Read the coordinates of a field sample by querying the candidate once
per compiled ordinary Boolean circuit. -/
def queryResidueSample {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (candidate : ParityCircuitOracle) (history : List (Coefficients h)) (remaining : Nat)
    (point : Coefficients h) : Coefficients h :=
  fun i => bit (R := ZMod 2) (candidate _ (compileResidue remaining modulus i cs (history ++ [point])))

end NPOracle.BinaryResidue
