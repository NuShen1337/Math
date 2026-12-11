import Theoretical.Transfer.Classical.EncodedINDClassicalAdvantage

set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.EncodedINDClassical
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedINDTwoStage

def emptyDescription (n : Nat) : ClassicalOracleBackend.Primitive n 0 where
  coins := 0
  circuit := NandArithmetic.Circuit.select Fin.elim0

theorem emptyDescription_law (n : Nat) (pub : Bits n) :
    (emptyDescription n).law pub = FiniteRealLaw.pure (fun i : Fin 0 => (Fin.elim0 i : Bool)) := by
  apply eq_of_expect_eq
  intro test
  simp only [ClassicalOracleBackend.Primitive.law, expect_map]
  have he : (emptyDescription n).run pub = fun _ => (fun i : Fin 0 => (Fin.elim0 i : Bool)) := by
    funext tape i
    exact Fin.elim0 i
  rw [he, expect_const, expect_pure]

theorem emptyDescription_polynomial (n : Nat → Nat) (hn : PolynomiallyBounded n) :
    ClassicalOracleBackend.PolynomialFamily (fun N => emptyDescription (n N)) := by
  exact ClassicalOracleBackend.polynomialFamily_of_dimensions _ hn
    (polynomiallyBounded_const 0) (polynomiallyBounded_const 0) (polynomiallyBounded_const 0)

def inversionCircuit (flip : Bool) : NandArithmetic.Circuit 1 1 :=
  if flip then NandArithmetic.Circuit.not else NandArithmetic.Circuit.select id

theorem inversionCircuit_eval (flip : Bool) (x : Bits 1) (i : Fin 1) :
    (inversionCircuit flip).eval x i = orientBit flip (x 0) := by
  fin_cases i
  cases flip <;> simp [inversionCircuit, orientBit]

def orientPrimitive {n : Nat} (p : ClassicalOracleBackend.Primitive n 1) (flip : Bool) :
    ClassicalOracleBackend.Primitive n 1 where
  coins := p.coins
  circuit := p.circuit.comp (inversionCircuit flip)

theorem orientPrimitive_law {n : Nat} (p : ClassicalOracleBackend.Primitive n 1)
    (flip : Bool) (input : Bits n) :
    (orientPrimitive p flip).law input =
      (p.law input).map (fun x _ => orientBit flip (x 0)) := by
  apply eq_of_expect_eq
  intro test
  simp only [ClassicalOracleBackend.Primitive.law, expect_map]
  apply expect_congr
  intro tape
  congr 1
  funext i
  simpa only [orientPrimitive, ClassicalOracleBackend.Primitive.run,
    NandArithmetic.Circuit.eval_comp] using inversionCircuit_eval flip (p.run input tape) i

theorem orientPrimitive_polynomial {n : Nat → Nat}
    (p : ∀ N, ClassicalOracleBackend.Primitive (n N) 1) (flip : Nat → Bool)
    (hp : ClassicalOracleBackend.PolynomialFamily p) :
    ClassicalOracleBackend.PolynomialFamily (fun N => orientPrimitive (p N) (flip N)) := by
  have hi : PolynomiallyBounded n := polynomiallyBounded_of_le hp (fun N => by
    dsimp only [ClassicalOracleBackend.measuredResource]; omega)
  have hc : PolynomiallyBounded (fun N => (p N).coins) := polynomiallyBounded_of_le hp (fun N => by
    dsimp only [ClassicalOracleBackend.measuredResource]; omega)
  have hg : PolynomiallyBounded (fun N => (p N).circuit.gates) := polynomiallyBounded_of_le hp (fun N => by
    dsimp only [ClassicalOracleBackend.measuredResource]; omega)
  apply ClassicalOracleBackend.polynomialFamily_of_dimensions
    (fun N => orientPrimitive (p N) (flip N)) hi hc (polynomiallyBounded_const 1)
  apply polynomiallyBounded_of_le (polynomiallyBounded_add hg (polynomiallyBounded_const 1))
  intro N
  simp only [orientPrimitive, NandArithmetic.Circuit.gates_comp]
  cases h : flip N <;> simp [inversionCircuit]

namespace Adversary
variable {p k s : Nat} (A : Adversary p k s)

def orientedFresh (flip : Bool) : ClassicalOracleBackend.Primitive (p+k) 1 :=
  orientPrimitive A.fresh flip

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

theorem orientedFresh_polynomial {p k s : Nat → Nat} (A : ∀ N, Adversary (p N) (k N) (s N))
    (h : Polynomial A) (flip : Nat → Bool) :
    ClassicalOracleBackend.PolynomialFamily (fun N => (A N).orientedFresh (flip N)) :=
  orientPrimitive_polynomial (fun N => (A N).fresh) flip (fresh_polynomial A h)

end Adversary
end NuSeal.EncodedINDClassical

#print axioms NuSeal.EncodedINDClassical.Adversary.oriented_signed_accuracy_eq_ind
#print axioms NuSeal.EncodedINDClassical.Adversary.orientedFresh_polynomial
