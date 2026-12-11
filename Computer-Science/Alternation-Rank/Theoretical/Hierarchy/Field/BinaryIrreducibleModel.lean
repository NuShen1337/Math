import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Monic

open scoped Polynomial

namespace NPOracle.BinaryIrreducible

def coefficientVectors : (n : Nat) → List (Fin n → ZMod 2)
  | 0 => [Fin.elim0]
  | n + 1 => (coefficientVectors n).map (Fin.cons 0) ++ (coefficientVectors n).map (Fin.cons 1)

noncomputable def polynomialOfVector : (n : Nat) → (Fin n → ZMod 2) → (ZMod 2)[X]
  | 0, _ => 0
  | n + 1, v => Polynomial.C (v 0) + Polynomial.X * polynomialOfVector n (fun i => v i.succ)

noncomputable def monicCandidate (n : Nat) (v : Fin n → ZMod 2) : (ZMod 2)[X] :=
  Polynomial.X ^ n + polynomialOfVector n v

noncomputable def candidates (n : Nat) : List (ZMod 2)[X] := (coefficientVectors n).map (monicCandidate n)

/-- Enumerate monic products with positive factor degrees summing to `n`. -/
noncomputable def candidateProducts (n : Nat) : List (ZMod 2)[X] :=
  (List.range (n - 1)).flatMap fun i =>
    (candidates (i + 1)).flatMap fun f => (candidates (n - (i + 1))).map (fun g => f * g)

def encodedCoeff {n : Nat} (v : Fin n → ZMod 2) (k : Nat) : ZMod 2 :=
  if hk : k < n then v ⟨k, hk⟩ else if k = n then 1 else 0

def convolutionCoeff {n m : Nat} (v : Fin n → ZMod 2) (w : Fin m → ZMod 2) (k : Nat) : ZMod 2 :=
  (List.ofFn (fun i : Fin (k + 1) => encodedCoeff v i * encodedCoeff w (k - i))).sum

def matchesProduct {n m l : Nat} (v : Fin n → ZMod 2) (a : Fin m → ZMod 2) (b : Fin l → ZMod 2) : Bool :=
  (List.range (n + 1)).all (fun k => decide (convolutionCoeff a b k = encodedCoeff v k))

def passesFactorTest {n : Nat} (v : Fin n → ZMod 2) : Bool :=
  (List.range (n - 1)).all (fun i => (coefficientVectors (i + 1)).all (fun a =>
    (coefficientVectors (n - (i + 1))).all (fun b => !(matchesProduct v a b))))

/-- Find the first monic irreducible polynomial, returning just the
coefficients below its leading one. The search uses finite lists and binary
coefficient convolution. -/
def findMonicIrreducible (n : Nat) : Option (Fin n → ZMod 2) :=
  if n = 0 then none else (coefficientVectors n).find? passesFactorTest

end NPOracle.BinaryIrreducible
