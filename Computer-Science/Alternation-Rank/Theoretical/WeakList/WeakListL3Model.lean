import Theoretical.WeakList.WeakListL2Model
import Theoretical.Hierarchy.Advice.UniformParityCheckModel
import Theoretical.Hierarchy.H2.H2ClosureModel

namespace NPOracle.WeakList

open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
  SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding
  RawParityWitnessVerifierTM BitOracleCount H2Lowness H2Closure

/-! ### L3: Uniform (advice-free) weak-list interface and parallel sum-check parameters -/

/-- Number of independent parallel copies of `UniformCheck` used at input length `n`
padded to length `N` (chosen so `20 * J_L3 < 4^K`). -/
def l3Copies (deg targets listSize rhoInv : Nat → Nat) (n N : Nat) : Nat :=
  let D := sudanD (deg N)
  let J0 := sudanJ (listSize N) D (rhoInv N)
  Nat.clog 2 (J0 * (UniformCheck.slots n * targets N + 1) + 1) + 10

/-- Total number of embedded targets `H' = UniformCheck.slots n * K * targets N`. -/
def l3Targets (deg targets listSize rhoInv : Nat → Nat) (n N : Nat) : Nat :=
  UniformCheck.slots n * l3Copies deg targets listSize rhoInv n N * targets N

/-- Curve sample count `J_L3 = sudanJ B D rhoInv * (H' + 1)` matching `sudan_l3_error_lt`. -/
def l3J (deg targets listSize rhoInv : Nat → Nat) (n N : Nat) : Nat :=
  sudanJ (listSize N) (sudanD (deg N)) (rhoInv N) *
    (l3Targets deg targets listSize rhoInv n N + 1)

/-- Weighted degree `W_L3 = sudanW J_L3 rhoInv`. -/
def l3W (deg targets listSize rhoInv : Nat → Nat) (n N : Nat) : Nat :=
  sudanW (l3J deg targets listSize rhoInv n N) (rhoInv N)

/-- Cantor–Zassenhaus root-finding rounds for L3 matching `sudan_l3_error_lt`. -/
def l3CZ (deg targets listSize rhoInv : Nat → Nat) (n N : Nat) : Nat :=
  let D := sudanD (deg N)
  let H' := l3Targets deg targets listSize rhoInv n N
  let W := l3W deg targets listSize rhoInv n N
  czRounds ((H' + 1) * (D + 1) * (W / D) ^ 2)

/-- Explicit field-size adequacy condition for L3 at source length `n` padded to `N`:
ensures `sudan_l3_error_lt` applies at `Q = 2^(fieldBits N)`. -/
def l3FieldAdequateAt (deg fieldBits targets listSize rhoInv : Nat → Nat) (n N : Nat) : Prop :=
  100000 * l3J deg targets listSize rhoInv n N *
      (l3Targets deg targets listSize rhoInv n N + 1) ≤
    2 ^ fieldBits N - 1

/-- Uniform (advice-free) weak-list interface for `parityLanguage` (Theorem L3, §A.4).
No advice is permitted in either the base embedding or the weak-list algorithm,
and the irreducible defining modulus of `𝔽_{2^(fieldBits n)}` is uniformly computable
in polynomial time. -/
structure UniformWeakListInterface where
  base : WeakListBase parityLanguage
  alg : WeakListAlgorithm base.dim base.fieldBits base.modulus base.cut base.poly
  baseNoAdv : base.advLen = 0
  algNoAdv : alg.advLen = 0
  modulusClocked :
    Writes (fun w : List Bool => w) (fun w => encField (base.modulus w.length))
  cutL3 : Nat
  fieldLarge : ∀ n N : Nat, cutL3 ≤ n → max n base.cut + 15 ≤ N →
    l3FieldAdequateAt base.deg.eval base.fieldBits.eval base.targets.eval
      alg.listSize.eval alg.rhoInv.eval n N

/-- Superpolynomial field-size growth predicate (`2^(fieldBits N)` eventually exceeds
every polynomial `N^k`), automatically satisfying `UniformWeakListInterface.fieldLarge`. -/
def SuperpolyField (fieldBits : Polynomial Nat) : Prop :=
  ∀ k : Nat, ∃ c : Nat, ∀ N : Nat, c ≤ N → N ^ k ≤ 2 ^ fieldBits.eval N

/-- Helper encoding a fixed-length list `w` of exact length `N` as `Transcript N`. -/
def listToTranscript {N : Nat} (w : List Bool) (hw : w.length = N) : Transcript N :=
  fun i => w[i.val]'(hw.symm ▸ i.isLt)

end NPOracle.WeakList
