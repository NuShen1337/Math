import Theoretical.Hierarchy.Field.BinaryResidueInterpolationModel
import Mathlib.Algebra.Field.ZMod

open scoped Polynomial

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def sumBooleanCodes {h : Nat} : (arity : Nat) → ((Fin arity → Bool) → Coefficients h) → Coefficients h
  | 0, term => term Fin.elim0
  | arity + 1, term => add
      (sumBooleanCodes arity (fun v => term (Fin.cons false v)))
      (sumBooleanCodes arity (fun v => term (Fin.cons true v)))

def localValueCode {h arity : Nat} (modulus : Coefficients h) (accepts : (Fin arity → Bool) → Bool)
    (values : Fin arity → Coefficients h) : Coefficients h :=
  sumBooleanCodes arity (fun assignment => if accepts assignment then
    productCodes modulus (List.ofFn fun i =>
      if assignment i then values i else subtract (oneCoeffs h) (values i))
  else fun _ => 0)

def traceCode {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (history : List (Coefficients h)) : Coefficients h :=
  productCodes modulus (cs.map fun c =>
    localValueCode modulus c.valid (fun j => history[c.wire j]?.getD (fun _ => 0)))

def equalCodes {h : Nat} (a b : Coefficients h) : Bool :=
  (List.ofFn (fun i : Fin h => decide (a i = b i))).all id

/-- Check a supplied sequence of interpolation messages using only binary
field arithmetic. The provider observes the previous challenges, the
remaining tail length, and the interpolation slot. -/
def passesSamples {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h)
    (provide : List (Coefficients h) → Nat → Fin (degreeBound cs + 1) → Coefficients h) :
    List (Coefficients h) → {r : Nat} → (Fin r → Coefficients h) → Coefficients h → Bool
  | history, 0, _, claim => equalCodes claim (traceCode modulus cs history)
  | history, r + 1, tape, claim =>
    let eval := interpolateValue modulus nodes (provide history r)
    equalCodes (add (eval (fun _ => 0)) (eval (oneCoeffs h))) claim &&
      passesSamples modulus cs nodes provide (history ++ [tape 0]) (fun i : Fin r => tape i.succ) (eval (tape 0))

noncomputable def sampleProver {h : Nat} (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))]
    (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → Coefficients h)
    (provide : List (Coefficients h) → Nat → Fin (degreeBound cs + 1) → Coefficients h)
    (decode : Residue modulus → Coefficients h) (total : Nat) (history : List (Residue modulus)) :
    (Residue modulus)[X] :=
  sampleInterpolation (fun i => quotientValue modulus (nodes i))
    (fun i => quotientValue modulus (provide (history.map decode) (total - (history.length + 1)) i))

end NPOracle.BinaryResidue
