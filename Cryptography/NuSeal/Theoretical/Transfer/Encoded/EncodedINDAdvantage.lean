import Theoretical.Transfer.Encoded.EncodedINDPostprocess
import Theoretical.Recovery.PublicExtractionMeanAdvantage

/-! Pointwise T3 identity for the actual full Born experiment.  The finite
trace law contains every A1 and A2 measurement branch and every ciphertext.
No law of classical A1 outputs is substituted for its private state. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.EncodedINDTwoStage
open EncodedOracleDAG FiniteRealLaw QuantumOracleBackend WrapperResources
open scoped BigOperators

def bitValue (b : Bool) : ℝ := if b then 1 else 0

theorem indicator_bitValue (b : Bool) :
    indicator (fun v : Bool => id v=true) b = bitValue b := by
  cases b <;> simp [indicator, bitValue]

theorem bitValue_not (b : Bool) : bitValue (!b) = 1-bitValue b := by
  cases b <;> norm_num [bitValue]

theorem fair_output_acceptance (m0 m1 guess : Bool) :
    (uniform Bool).expect (fun b => bitValue (outputBit (Adversary.triple m0 m1 guess) b)) =
      if m0=m1 then 1/2 else if guess then bitValue m1 else bitValue m0 := by
  cases m0 <;> cases m1 <;> cases guess <;>
    norm_num [expect, uniform, Fintype.sum_bool, outputBit, Adversary.triple, bitValue]

theorem code_classical_sub {c q : Nat} (code : Code c q) (state : Configuration c q)
    (f g : Bits c → ℝ) :
    code.expectClassical state (fun mem => f mem-g mem) =
      code.expectClassical state f-code.expectClassical state g := by
  simp [Code.expectClassical, Code.expectOutput, mul_sub, Finset.sum_sub_distrib]

theorem code_classical_const {c q : Nat} (code : Code c q) (state : Configuration c q)
    (a : ℝ) : code.expectClassical state (fun _ => a) = mass state.quantum*a :=
  code.expectOutput_const state a

namespace Adversary
variable {p k : Nat} (A : Adversary p k)

abbrev INDTrace := A.first.Trace × (Bits k × A.second.Trace)

/-- Complete trace law for a fixed public key and challenge index.  A1's
unnormalized quantum output is passed once to A2, with no normalization or
postselection. Encryption is sampled after the classical messages are chosen. -/
def indTraceLaw (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k)) (challenge : Bool) :
    FiniteRealLaw A.INDTrace where
  weight trace :=
    let state := A.first.run (A.initial pub) trace.1
    (enc (A.message state challenge)).weight trace.2.1 *
      mass (A.second.run (A.receive state trace.2.1) trace.2.2).quantum
  nonneg _ := mul_nonneg (FiniteRealLaw.nonneg _ _) (mass_nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Code.run_mass, receive]
    simp only [← Finset.sum_mul, FiniteRealLaw.total, one_mul]
    rw [Code.run_mass]
    exact mass_zeroState _

def indLaw (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k)) (challenge : Bool) :
    FiniteRealLaw Bool :=
  (A.indTraceLaw pub enc challenge).map (fun trace =>
    (A.second.run (A.receive (A.first.run (A.initial pub) trace.1) trace.2.1)
      trace.2.2).classical A.guess)

def guessAcceptance (state : Configuration (p+A.privateWidth) A.quantumExtra)
    (cipher : Bits k) : ℝ :=
  A.second.expectClassical (A.receive state cipher) (fun mem => bitValue (mem A.guess))

theorem indLaw_acceptance (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k))
    (challenge : Bool) :
    (A.indLaw pub enc challenge).testAcceptance id =
      ∑ path : A.first.Trace,
        (enc (A.message (A.first.run (A.initial pub) path) challenge)).expect
          (A.guessAcceptance (A.first.run (A.initial pub) path)) := by
  unfold testAcceptance prob indLaw
  rw [expect_map]
  unfold expect indTraceLaw
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro path _
  rw [Fintype.sum_prod_type]
  simp only [guessAcceptance, Code.expectClassical, Code.expectOutput, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro cipher _
  apply Finset.sum_congr rfl
  intro path2 _
  simp only [id_eq, bitValue, indicator]
  ring

def freshLaw (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k)) (message : Bool) :
    FiniteRealLaw Bool :=
  (enc message).bind (fun cipher =>
    (A.fresh.law (Fin.append pub cipher)).map (fun bits => bits 0))

def decoderAcceptance (state : Configuration (p+A.privateWidth) A.quantumExtra)
    (cipher : Bits k) : ℝ :=
  A.continuation state cipher (fun x =>
    (uniform Bool).expect (fun b => bitValue (outputBit x b)))

theorem freshLaw_acceptance (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k))
    (message : Bool) :
    (A.freshLaw pub enc message).testAcceptance id =
      ∑ path : A.first.Trace,
        (enc message).expect (A.decoderAcceptance (A.first.run (A.initial pub) path)) := by
  unfold testAcceptance prob freshLaw
  rw [expect_bind]
  simp only [expect_map]
  simp only [indicator_bitValue]
  simp only [fresh_law_expect]
  unfold expect decoderAcceptance
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro path _
  simp only [Finset.mul_sum]
  rfl

theorem decoderAcceptance_formula (state : Configuration (p+A.privateWidth) A.quantumExtra)
    (cipher : Bits k) :
    A.decoderAcceptance state cipher =
      if A.message state false=A.message state true then mass state.quantum/2
      else if A.message state false then mass state.quantum-A.guessAcceptance state cipher
      else A.guessAcceptance state cipher := by
  unfold decoderAcceptance continuation
  simp only [fair_output_acceptance]
  cases A.message state false <;> cases A.message state true
  · simp only [↓reduceIte]
    rw [code_classical_const]
    simp [receive, div_eq_mul_inv]
  · simp only [Bool.false_eq_true, ↓reduceIte, bitValue]
    rfl
  · simp only [Bool.true_eq_false, ↓reduceIte, bitValue]
    have htest : (fun mem : Bits ((p+A.privateWidth)+k) =>
        if mem A.guess = true then (0:ℝ) else 1) =
        (fun mem => 1-bitValue (mem A.guess)) := by
      funext mem; cases mem A.guess <;> norm_num [bitValue]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htest, code_classical_sub, code_classical_const]
    simp only [receive, mul_one, guessAcceptance]
  · simp only [↓reduceIte]
    rw [code_classical_const]
    simp [receive, div_eq_mul_inv]

theorem branch_difference (state : Configuration (p+A.privateWidth) A.quantumExtra)
    (enc : Bool → FiniteRealLaw (Bits k)) :
    (enc true).expect (A.decoderAcceptance state) -
      (enc false).expect (A.decoderAcceptance state) =
    (enc (A.message state true)).expect (A.guessAcceptance state) -
      (enc (A.message state false)).expect (A.guessAcceptance state) := by
  change (enc true).expect (fun cipher => A.decoderAcceptance state cipher) -
    (enc false).expect (fun cipher => A.decoderAcceptance state cipher) = _
  simp only [decoderAcceptance_formula]
  cases A.message state false <;> cases A.message state true <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      expect_const, expect_sub] <;> ring

/-- T3 pointwise signed accuracy equals the original two-stage IND advantage.
The equality averages every A1 outcome, including its correlated quantum state. -/
theorem signed_accuracy_eq_ind (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k)) :
    signedAdvantage (A.freshLaw pub enc false) (A.freshLaw pub enc true) id =
      signedAdvantage (A.indLaw pub enc false) (A.indLaw pub enc true) id := by
  unfold signedAdvantage
  rw [freshLaw_acceptance, freshLaw_acceptance, indLaw_acceptance, indLaw_acceptance]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro path _
  exact A.branch_difference _ enc

end Adversary
end NuSeal.EncodedINDTwoStage

#print axioms NuSeal.EncodedINDTwoStage.Adversary.indTraceLaw
#print axioms NuSeal.EncodedINDTwoStage.Adversary.signed_accuracy_eq_ind
