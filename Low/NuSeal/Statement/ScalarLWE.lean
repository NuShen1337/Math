module

public import Statement.ScalarBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA MeasureTheory

/-- Precision of the unrounded scalar normal, in the density exp(-rate * x²). -/
noncomputable abbrev rate : ℝ := 1/(2*(sigma : ℝ)^2)

noncomputable def gaussianMass (z : ZMod q) : ℝ :=
  (∫ x : ℝ, if ((⌊x+1/2⌋ : ℤ) : ZMod q) = z then Real.exp (-rate*x^2) else 0) /
    Real.sqrt (Real.pi/rate)

noncomputable def noiseMass (e : Response) : ℝ := ∏ j, gaussianMass (e j)
abbrev Test := PublicKey → Response → ℝ

/-- Uniform public matrix, one shared uniform scalar mask, and independent rounded normal errors. -/
noncomputable def lweReal (test : Test) : ℝ :=
  mean fun pk => mean fun r : Mask => ∑ e : Response, noiseMass e *
    test pk (fun i => (linear pk r i : ZMod q) + e i)

noncomputable def lweUniform (test : Test) : ℝ := mean fun pk => mean (test pk)
noncomputable def lweGap (test : Test) : ℝ := |lweReal test - lweUniform test|

abbrev Adversary (A : Type) (Q D : Nat) := PublicKey → A → Game EncryptionTape Cipher bits bits false Q D

/-- Run the original CPA simulator after applying the chosen message shift and actual grid tape. -/
noncomputable def testBranch {A : Type} [Fintype A] {Q D} (adv : Adversary A Q D)
    (β : Bool) (pk : PublicKey) (y : Response) : ℝ :=
  mean fun a : A => mean fun s₀ : Word bits => mean fun s₁ : Word bits => mean fun u : GridTape =>
    ev (hit s₀) (sim (encrypt pk) (gridCipher (y + offset (pick β s₀ s₁)) u) (adv pk a) [] [] none)

noncomputable def lweTest {A : Type} [Fintype A] {Q D} (adv : Adversary A Q D) : Test :=
  fun pk y => (testBranch adv false pk y + (1-testBranch adv true pk y))/2

/-- A classical one-challenge CPA test. Its private tape includes the coins of both stages. -/
structure CPAPlayer (R : Type) where
  message : PublicKey → R → Bool → Word bits
  guess : PublicKey → R → Cipher → Bool

noncomputable def chosenWin {R : Type} [Fintype R] (p : CPAPlayer R) : ℝ :=
  mean fun w : KeyTape => mean fun t : EncryptionTape => mean fun a : R => mean fun b : Bool =>
    let pk := (keygen w).1
    indicator (p.guess pk a (encrypt pk (p.message pk a b) t) == b)

noncomputable def chosenTest {R : Type} [Fintype R] (p : CPAPlayer R) : Test := fun pk y =>
  mean fun u : GridTape => mean fun a : R => mean fun b : Bool =>
    indicator (p.guess pk a (gridCipher (y + offset (p.message pk a b)) u) == b)

end NuSeal.OriginalScalar
