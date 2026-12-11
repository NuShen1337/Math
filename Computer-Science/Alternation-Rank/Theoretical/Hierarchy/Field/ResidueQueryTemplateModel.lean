import Theoretical.Machines.Core.QueryTemplateTMModel
import Theoretical.Hierarchy.Field.BinaryResidueCircuitModel
import Theoretical.Rank.ActualRankEncodingModel

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit

inductive QuerySlot (h : Nat) where
  | fixed (bit : Bool)
  | compare (wire : Nat) (value : Coefficients h)

def slotStatus {h : Nat} : QuerySlot h → QueryTemplateTM.Piece
  | .fixed bit => .fixed bit
  | .compare _ _ => .nextBit

def slotComparison {h : Nat} (history : List (Coefficients h)) : QuerySlot h → Option Bool
  | .fixed _ => none
  | .compare wire x => some (equalCodes (history[wire]?.getD (fun _ => 0)) x)

def slotValue {h : Nat} (history : List (Coefficients h)) : QuerySlot h → Bool
  | .fixed bit => bit
  | .compare wire x => equalCodes (history[wire]?.getD (fun _ => 0)) x

def fixedWord {h : Nat} (bits : List Bool) : List (QuerySlot h) := bits.map QuerySlot.fixed

def groupTemplate {h : Nat} (any : Bool) (children : List (List (QuerySlot h))) : List (QuerySlot h) :=
  fixedWord ([true, false, any] ++ ThresholdEncoding.unary children.length) ++ children.flatten

def bothTemplate {h : Nat} (left right : List (QuerySlot h)) : List (QuerySlot h) := groupTemplate false [left, right]

def inputTemplate {h : Nat} (w gates length index : Nat) (x : Coefficients h) : List (QuerySlot h) :=
  if index < length then [.fixed false, .fixed false, .compare index x]
  else fixedWord (ThresholdEncoding.encodeFormula
    (residueInputEquals (w := w) (gates := gates) (List.replicate length (fun _ => 0)) index x))

def rowTermTemplate {h : Nat} (w : Nat) (modulus : Coefficients h) (length : Nat) (c : Constraint)
    {gates : Nat} (j : Fin gates) (previous : Coefficients h) (args : Fin c.arity → Coefficients h) :
    List (QuerySlot h) :=
  bothTemplate (groupTemplate false (List.ofFn fun i : Fin c.arity => inputTemplate w gates length (c.wire i) (args i)))
    (bothTemplate (fixedWord (ThresholdEncoding.encodeFormula (codeEquals (w := w) (vectorCode h) j.castSucc previous)))
      (fixedWord (ThresholdEncoding.encodeFormula (codeEquals (w := w) (vectorCode h) j.succ
        (multiply modulus previous (localValueCode modulus c.valid args))))))

def rowTemplate {h : Nat} (w : Nat) (modulus : Coefficients h) (length : Nat) (c : Constraint)
    {gates : Nat} (j : Fin gates) : List (QuerySlot h) :=
  groupTemplate true ((coefficientVectors h).flatMap fun previous => (tuples (coefficientVectors h) c.arity).map fun args =>
    rowTermTemplate w modulus length c j previous args)

/-- The template depends on the prefix length. Every dependence on the
prefix values appears as a comparison slot. -/
def residueQueryTemplate {h : Nat} (w : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (length : Nat) : List (QuerySlot h) :=
  fixedWord (ThresholdEncoding.unary 1 ++ ThresholdEncoding.unary (w + (cs.length + 1) * h)) ++
  bothTemplate (fixedWord (ThresholdEncoding.encodeFormula (codeEquals (w := w) (vectorCode h)
      (0 : Fin (cs.length + 1)) (oneCoeffs h))))
    (bothTemplate (groupTemplate false (List.ofFn fun j : Fin cs.length => rowTemplate w modulus length cs[j.val] j))
      (fixedWord (ThresholdEncoding.encodeFormula (residueOutputFormula (w := w) (gates := cs.length) coord))))

end NPOracle.BinaryResidue
