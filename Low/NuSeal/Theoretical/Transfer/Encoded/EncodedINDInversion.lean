import Theoretical.Transfer.Encoded.EncodedINDAdvantage

/-! The inversion bit is fixed once per security index.  It is part of the
finite nonuniform program, never selected from a key, a probe or a lucky A1
state.  Appending its actual NAND code preserves polynomial resources. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.EncodedINDTwoStage
open EncodedOracleDAG FiniteRealLaw QuantumOracleBackend WrapperResources

/-- H returns a fixed empty classical description. All A1 work belongs to the
fresh decoder; H has no quantum token or cached first-stage outcome. -/
def emptyDescription (n : Nat) : Primitive n 0 where
  classicalPrivate := 0
  quantumExtra := 0
  code := .nil
  output i := Fin.elim0 i

theorem emptyDescription_law (n : Nat) (input : Bits n) :
    (emptyDescription n).law input = FiniteRealLaw.pure (fun i : Fin 0 => (Fin.elim0 i : Bool)) := by
  apply eq_of_expect_eq
  intro test
  rw [Primitive.law_expectOutput, expect_pure]
  simp only [emptyDescription, Code.expectOutput_nil, Primitive.initial,
    mass_zeroState, one_mul]
  congr 1
  funext i
  exact Fin.elim0 i

theorem emptyDescription_polynomial (n : Nat → Nat) (hn : PolynomiallyBounded n) :
    PolynomialFamily (fun N => emptyDescription (n N)) := by
  apply polynomialFamily_of_dimensions (fun N => emptyDescription (n N)) hn
    (polynomiallyBounded_const 0) (polynomiallyBounded_const 0) (polynomiallyBounded_const 0)
  exact polynomiallyBounded_const 0

def orientBit (flip bit : Bool) : Bool := if flip then !bit else bit

def inversion (flip : Bool) : Primitive 1 1 :=
  fromNand (if flip then NandArithmetic.Circuit.not else NandArithmetic.Circuit.select id)

theorem inversion_law (flip : Bool) (x : Bits 1) :
    (inversion flip).law x = FiniteRealLaw.pure (fun _ : Fin 1 => orientBit flip (x 0)) := by
  unfold inversion
  rw [fromNand_law]
  congr 1
  funext i
  fin_cases i
  cases flip <;> simp [orientBit]

theorem inversion_polynomial (flip : Nat → Bool) : PolynomialFamily (fun N => inversion (flip N)) := by
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_const ((inversion false).measuredResource+(inversion true).measuredResource))
  intro N
  change (inversion (flip N)).measuredResource ≤ _
  cases h : flip N <;> omega

def orientPrimitive {n : Nat} (p : Primitive n 1) (flip : Bool) : Primitive n 1 :=
  p.flatSequence (inversion flip)

theorem orientPrimitive_law {n : Nat} (p : Primitive n 1) (flip : Bool) (input : Bits n) :
    (orientPrimitive p flip).law input =
      (p.law input).map (fun x _ => orientBit flip (x 0)) := by
  apply eq_of_expect_eq
  intro test
  rw [orientPrimitive, Primitive.flatSequence_law, expect_bind, expect_map]
  simp only [inversion_law, expect_pure]

theorem orientPrimitive_polynomial {n : Nat → Nat}
    (p : ∀ N, Primitive (n N) 1) (flip : Nat → Bool) (hp : PolynomialFamily p) :
    PolynomialFamily (fun N => orientPrimitive (p N) (flip N)) :=
  polynomialFamily_flatSequence p (fun N => inversion (flip N)) hp (inversion_polynomial flip)

theorem signedAdvantage_orient (mu0 mu1 : FiniteRealLaw Bool) (flip : Bool) :
    signedAdvantage (mu0.map (orientBit flip)) (mu1.map (orientBit flip)) id =
      if flip then -signedAdvantage mu0 mu1 id else signedAdvantage mu0 mu1 id := by
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold signedAdvantage testAcceptance prob
    simp only [expect_map, orientBit, Bool.false_eq_true, ↓reduceIte]
  · unfold signedAdvantage testAcceptance prob
    simp only [expect_map, orientBit, ↓reduceIte]
    have htest : (fun b : Bool => indicator (fun b => id b=true) (!b)) =
        (fun b => 1-indicator (fun b => id b=true) b) := by
      funext b; cases b <;> norm_num [indicator]
    rw [htest, expect_sub, expect_sub, expect_const, expect_const]
    ring

/-- This sign is a function of the index's overall real advantage only.
Its executable representation at each index is one fixed Boolean advice bit. -/
def negativeSign (advantage : Nat → ℝ) (N : Nat) : Bool := decide (advantage N<0)

theorem orient_negativeSign (advantage : Nat → ℝ) (N : Nat) :
    (if negativeSign advantage N then -advantage N else advantage N) = |advantage N| := by
  unfold negativeSign
  by_cases h : advantage N<0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

namespace Adversary
variable {p k : Nat} (A : Adversary p k)

def orientedFresh (flip : Bool) : Primitive (p+k) 1 := orientPrimitive A.fresh flip

def orientedFreshLaw (flip : Bool) (pub : Bits p)
    (enc : Bool → FiniteRealLaw (Bits k)) (message : Bool) : FiniteRealLaw Bool :=
  (enc message).bind (fun cipher =>
    ((A.orientedFresh flip).law (Fin.append pub cipher)).map (fun bits => bits 0))

theorem orientedFreshLaw_eq (flip : Bool) (pub : Bits p)
    (enc : Bool → FiniteRealLaw (Bits k)) (message : Bool) :
    A.orientedFreshLaw flip pub enc message =
      (A.freshLaw pub enc message).map (orientBit flip) := by
  apply eq_of_expect_eq
  intro test
  simp only [orientedFreshLaw, orientedFresh, orientPrimitive_law, freshLaw,
    expect_bind, expect_map]

theorem oriented_signed_accuracy_eq_ind (flip : Bool) (pub : Bits p)
    (enc : Bool → FiniteRealLaw (Bits k)) :
    signedAdvantage (A.orientedFreshLaw flip pub enc false)
      (A.orientedFreshLaw flip pub enc true) id =
      if flip then -signedAdvantage (A.indLaw pub enc false) (A.indLaw pub enc true) id
      else signedAdvantage (A.indLaw pub enc false) (A.indLaw pub enc true) id := by
  rw [orientedFreshLaw_eq, orientedFreshLaw_eq, signedAdvantage_orient, signed_accuracy_eq_ind]

theorem orientedFresh_polynomial {p k : Nat → Nat} (A : ∀ N, Adversary (p N) (k N))
    (h : Polynomial A) (flip : Nat → Bool) :
    PolynomialFamily (fun N => (A N).orientedFresh (flip N)) :=
  orientPrimitive_polynomial (fun N => (A N).fresh) flip (fresh_polynomial A h)

end Adversary
end NuSeal.EncodedINDTwoStage

#print axioms NuSeal.EncodedINDTwoStage.orientPrimitive_law
#print axioms NuSeal.EncodedINDTwoStage.Adversary.oriented_signed_accuracy_eq_ind
#print axioms NuSeal.EncodedINDTwoStage.Adversary.orientedFresh_polynomial
