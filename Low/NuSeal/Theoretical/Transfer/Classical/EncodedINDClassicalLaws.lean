import Theoretical.Transfer.Classical.EncodedINDClassical
import Theoretical.Transfer.Encoded.EncodedINDInversion

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.EncodedINDClassical
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedINDTwoStage

theorem expect_uniform_oneBit (test : Bool → ℝ) :
    (uniform (Bits 1)).expect (fun v => test (v 0)) = (uniform Bool).expect test := by
  simp only [expect, uniform]
  rw [QuantumOracleBackend.sum_bits_succ]
  simp []

namespace Adversary
variable {p k s : Nat} (A : Adversary p k s)

theorem fresh_law_expect (pub : Bits p) (cipher : Bits k) (test : Bits 1 → ℝ) :
    (A.fresh.law (Fin.append pub cipher)).expect test =
      (A.first.law pub).expect (fun state =>
        (A.second.law (A.secondInput pub state cipher)).expect (fun guess =>
          (uniform Bool).expect (fun fair => test (fun _ =>
            outputBit (EncodedINDTwoStage.Adversary.triple (state 0) (state 1) (guess 0)) fair)))) := by
  simp only [ClassicalOracleBackend.Primitive.law, expect_map]
  change (uniform (Bits (A.first.coins+(A.second.coins+1)))).expect _ = _
  rw [ClassicalOracleBackend.expect_uniform_append]
  apply expect_congr
  intro t1
  rw [ClassicalOracleBackend.expect_uniform_append]
  apply expect_congr
  intro t2
  simp only [fresh_run]
  exact expect_uniform_oneBit (fun b => test (fun _ : Fin 1 =>
    outputBit (EncodedINDTwoStage.Adversary.triple (A.first.run pub t1 0)
      (A.first.run pub t1 1)
      (A.second.run (A.secondInput pub (A.first.run pub t1) cipher) t2 0)) b))

def Polynomial {p k s : Nat → Nat} (A : ∀ N, Adversary (p N) (k N) (s N)) : Prop :=
  PolynomiallyBounded p ∧ PolynomiallyBounded k ∧ PolynomiallyBounded s ∧
  ClassicalOracleBackend.PolynomialFamily (fun N => (A N).first) ∧
  ClassicalOracleBackend.PolynomialFamily (fun N => (A N).second)

theorem fresh_polynomial {p k s : Nat → Nat} (A : ∀ N, Adversary (p N) (k N) (s N))
    (h : Polynomial A) : ClassicalOracleBackend.PolynomialFamily (fun N => (A N).fresh) := by
  have hc1 : PolynomiallyBounded (fun N => (A N).first.coins) :=
    polynomiallyBounded_of_le h.2.2.2.1 (fun N => by
      dsimp only [ClassicalOracleBackend.measuredResource]; omega)
  have hc2 : PolynomiallyBounded (fun N => (A N).second.coins) :=
    polynomiallyBounded_of_le h.2.2.2.2 (fun N => by
      dsimp only [ClassicalOracleBackend.measuredResource]; omega)
  have hg1 : PolynomiallyBounded (fun N => (A N).first.circuit.gates) :=
    polynomiallyBounded_of_le h.2.2.2.1 (fun N => by
      dsimp only [ClassicalOracleBackend.measuredResource]; omega)
  have hg2 : PolynomiallyBounded (fun N => (A N).second.circuit.gates) :=
    polynomiallyBounded_of_le h.2.2.2.2 (fun N => by
      dsimp only [ClassicalOracleBackend.measuredResource]; omega)
  apply ClassicalOracleBackend.polynomialFamily_of_dimensions
  · exact polynomiallyBounded_add h.1 h.2.1
  · exact polynomiallyBounded_add hc1 (polynomiallyBounded_add hc2 (polynomiallyBounded_const 1))
  · exact polynomiallyBounded_const 1
  · simpa only [fresh_gates] using polynomiallyBounded_add
      (polynomiallyBounded_add hg1 hg2) (polynomiallyBounded_const postCircuit.gates)

def message (state : Bits (2+s)) (index : Bool) : Bool := if index then state 1 else state 0

def secondLaw (pub : Bits p) (state : Bits (2+s))
    (enc : Bool → FiniteRealLaw (Bits k)) (plaintext : Bool) : FiniteRealLaw Bool :=
  (enc plaintext).bind (fun cipher =>
    (A.second.law (A.secondInput pub state cipher)).map (fun bits => bits 0))

def indLaw (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k)) (index : Bool) :
    FiniteRealLaw Bool :=
  (A.first.law pub).bind (fun state => A.secondLaw pub state enc (message state index))

def freshLaw (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k)) (plaintext : Bool) :
    FiniteRealLaw Bool :=
  (enc plaintext).bind (fun cipher =>
    (A.fresh.law (Fin.append pub cipher)).map (fun bits => bits 0))

end Adversary
end NuSeal.EncodedINDClassical

#print axioms NuSeal.EncodedINDClassical.Adversary.fresh_law_expect
#print axioms NuSeal.EncodedINDClassical.Adversary.fresh_polynomial
