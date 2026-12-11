import Theoretical.Hierarchy.Field.BinaryResidueCircuitModel
import Theoretical.Hierarchy.Field.CertifiedCoordinateCheckerModel
import Theoretical.Hierarchy.Field.CoordinateCheckerResourcesModel
import Mathlib.Computability.StateTransition

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision

def encodedMessageDecision {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (history : List (Coefficients h)) (remaining : Nat) :
    OracleDecision CircuitQuery (Fin (degreeBound cs + 1) → Coefficients h) :=
  .andThen (fun answers => .result (fun j i => bit (R := ZMod 2) (answers j i))) <|
  .collect (degreeBound cs + 1) (fun j => OracleDecision.collect h fun i =>
    .ask ⟨_, compileResidue remaining modulus i cs (history ++ [nodes j])⟩ .result)

/-- Check encoded coordinates with an explicit oracle instruction for
every query. Arithmetic and circuit construction use coefficient vectors. -/
def encodedCheckerDecision {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) :
    List (Coefficients h) → {r : Nat} → (Fin r → Coefficients h) → Coefficients h → OracleDecision CircuitQuery Bool
  | history, 0, _, claim => .result (equalCodes claim (traceCode modulus cs history))
  | history, r + 1, tape, claim =>
    .andThen (fun samples =>
      let eval := interpolateValue modulus nodes samples
      if equalCodes (add (eval (fun _ => 0)) (eval (oneCoeffs h))) claim then
        encodedCheckerDecision modulus cs nodes (history ++ [tape 0]) (fun i : Fin r => tape i.succ) (eval (tape 0))
      else .result false)
      (encodedMessageDecision modulus cs nodes history r)

inductive QueryVerdict where
  | returned (bit : Bool)
  | outOfQueries
  | queryTooLong
  deriving DecidableEq

inductive QueryState where
  | running (fuel : Nat) (tree : OracleDecision CircuitQuery Bool)
  | finished (outcome : QueryVerdict)

def typedAnswer (answer : List Bool → Bool) (q : CircuitQuery) : Bool :=
  answer (ActualRankEncoding.encodeCircuit q.2)

/-- Check the remaining query count and actual serialized length before
passing a word to the oracle. A failed check halts the protocol. -/
def queryStep (maxBits : Nat) (answer : List Bool → Bool) : QueryState → Option QueryState
  | .finished _ => none
  | .running _ (.result b) => some (.finished (.returned b))
  | .running 0 (.ask _ _) => some (.finished .outOfQueries)
  | .running (fuel + 1) (.ask q next) =>
    if (ActualRankEncoding.encodeCircuit q.2).length ≤ maxBits then
      some (.running fuel (next (typedAnswer answer q)))
    else some (.finished .queryTooLong)

/-- Execute the guarded oracle protocol recursively with the same
operator-level clock as `queryStep`. -/
def runGuarded (maxBits : Nat) (answer : List Bool → Bool) : Nat → OracleDecision CircuitQuery Bool → QueryVerdict
  | _, .result b => .returned b
  | 0, .ask _ _ => .outOfQueries
  | fuel + 1, .ask q next =>
    if (ActualRankEncoding.encodeCircuit q.2).length ≤ maxBits then
      runGuarded maxBits answer fuel (next (typedAnswer answer q))
    else .queryTooLong

end NPOracle.BinaryResidue
