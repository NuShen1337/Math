import Theoretical.WeakList.WeakListAlgoModel
import Theoretical.WeakList.WeakListCurveModel
import Theoretical.Hierarchy.Advice.TimedAdviceModel
import Theoretical.Machines.Core.FixedBatchAdviceModel
import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Hierarchy.H2.H2LownessModel
import Theoretical.Hierarchy.H2.H2ClosureModel
import Theoretical.Hierarchy.Toda.TodaH1Model
import Theoretical.Machines.BitOracle.BitEmitModel
import Theoretical.Machines.Core.ThresholdEncodingModel

namespace NPOracle.WeakList

open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
  SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding
  TodaExistential.Timed H2Lowness H2Closure

/-! ### L1 parameters (checkpoint count & majority repetitions) -/

/-- Log₂ of the checkpoint-fixing sample size `T = 2^k` (a power of two so
selecting a checkpoint index from `k` fair coin bits incurs zero rejection error). -/
def checkpointLog (inputBits : Nat) : Nat :=
  Nat.clog 2 (1000 * (inputBits + 1) + 1)

/-- Number of fixed check points `(a_r, Z(a_r))` stored in L1 advice. -/
def checkpointCount (inputBits : Nat) : Nat :=
  2 ^ checkpointLog inputBits

/-- Half-width `k` for `2 * k`-fold majority amplification reducing decoder error
from `≤ 1/10` to `≤ 1 / (100 * (targets + 1))`. -/
def majorityHalf (targets : Nat) : Nat :=
  6 * (Nat.clog 2 (100 * (targets + 1) + 1) + 2)

/-- Even repetition count `2 * majorityHalf targets` for `majorityOpt`. -/
def majorityReps (targets : Nat) : Nat :=
  2 * majorityHalf targets

/-- Convert `Transcript k` (little-endian bits) to `Fin (2 ^ k)`. -/
def bitsToFin {k : Nat} (t : Transcript k) : Fin (2 ^ k) :=
  ⟨∑ i : Fin k, if t i then 2 ^ i.val else 0, by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun i => t i.castSucc)
      simp only [Fin.val_castSucc, Fin.val_last]
      cases t (Fin.last k) <;> simp [Nat.pow_succ] <;> omega⟩

/-- Little-endian binary encoding `Fin (2 ^ k) → Transcript k`. -/
def finToBits {k : Nat} (j : Fin (2 ^ k)) : Transcript k :=
  fun i => j.val.testBit i.val

/-- Convert `Fin (2 ^ k)` in `Transcript k` using `checkpointLog`. -/
def checkpointBits (inputBits : Nat) : Nat := checkpointLog inputBits

/-! ### Advised single-batch SAT-oracle reduction (Feigenbaum–Fortnow interface) -/

/-- A single-batch randomized SAT-oracle decision procedure with polynomial-size
length-dependent advice, uniform `BitEmit` query generation and post-processing,
and input-independent SAT-YES marginals above `cut`. -/
structure AdvisedSingleBatch (L : List Bool → Prop) where
  advLen : Polynomial Nat
  coins : Polynomial Nat
  slots : Polynomial Nat
  queryCap : Polynomial Nat
  cut : Nat
  adv : ∀ n, Transcript (advLen.eval n)
  ask : ∀ n, Transcript n → Transcript (advLen.eval n) → Transcript (coins.eval n) → Fin (slots.eval n) → List Bool
  askLen : ∀ n x a r j, (ask n x a r j).length ≤ queryCap.eval n
  decide : ∀ n, Transcript n → Transcript (advLen.eval n) → Transcript (coins.eval n) → Transcript (slots.eval n) → Bool
  askClocked :
    Writes
      (fun z : Σ n : Nat, Transcript n × Transcript (advLen.eval n) × Transcript (coins.eval n) × Fin (slots.eval n) =>
        frame (List.ofFn z.2.1) (frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (unary z.2.2.2.2.val))))
      (fun z => ask z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  decideClocked :
    Tests
      (fun z : Σ n : Nat, Transcript n × Transcript (advLen.eval n) × Transcript (coins.eval n) × Transcript (slots.eval n) =>
        frame (List.ofFn z.2.1) (frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2))))
      (fun z => decide z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  marginal : ∀ n, cut ≤ n → ∀ (x y : Transcript n) (j : Fin (slots.eval n)),
    eventCount (Transcript (coins.eval n)) (fun r => answerBit (ask n x (adv n) r j) = true) =
      eventCount (Transcript (coins.eval n)) (fun r => answerBit (ask n y (adv n) r j) = true)
  accurate : ∀ n, cut ≤ n → ∀ x : Transcript n,
    (99 / 100 : ℝ) ≤ FiniteConcentration.uniformMean
      (BatchAdvice.boundedScore (fun u : Transcript n => BitOracleTime.characteristic L (List.ofFn u))
        (fun u r j => answerBit (ask n u (adv n) r j))
        (fun u r ans => decide n u (adv n) r ans) x)

/-! ### Weak-list self-correction interface over binary extension fields `𝔽_{2^h}` -/

/-- A single-batch (possibly advised) weak-list SAT-oracle algorithm for a family
of multivariate polynomials `poly n` over `𝔽_{2^(fieldBits n)}`. -/
structure WeakListAlgorithm
    (dim fieldBits : Polynomial Nat)
    (modulus : ∀ n, Coefficients (fieldBits.eval n))
    (cut : Nat)
    (poly : ∀ n, MvPolynomial (Fin (dim.eval n)) (Residue (modulus n))) where
  listSize : Polynomial Nat
  rhoInv : Polynomial Nat
  coins : Polynomial Nat
  slots : Polynomial Nat
  queryCap : Polynomial Nat
  advLen : Polynomial Nat
  adv : ∀ n, Transcript (advLen.eval n)
  ask : ∀ n, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) →
    Transcript (coins.eval n) → Transcript (advLen.eval n) →
    Coefficients (fieldBits.eval n) → Fin (slots.eval n) → List Bool
  askLen : ∀ n u r a m j, (ask n u r a m j).length ≤ queryCap.eval n
  listOut : ∀ n, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) →
    Transcript (coins.eval n) → Transcript (advLen.eval n) →
    Coefficients (fieldBits.eval n) → Transcript (slots.eval n) →
    Fin (listSize.eval n) → Option (Coefficients (fieldBits.eval n))
  askClocked :
    Writes
      (fun z : Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
          Transcript (coins.eval n) × Transcript (advLen.eval n) ×
          Coefficients (fieldBits.eval n) × Fin (slots.eval n) =>
        frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (unary z.2.2.2.2.2.val))))))
      (fun z => ask z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
  listOutClocked :
    Writes
      (fun z : Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
          Transcript (coins.eval n) × Transcript (advLen.eval n) ×
          Coefficients (fieldBits.eval n) × Transcript (slots.eval n) =>
        frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (List.ofFn z.2.2.2.2.2))))))
      (fun z => encOptVec (fieldBits.eval z.1) encField
        (listOut z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2))
  rhoPos : ∀ n, cut ≤ n → 1 ≤ rhoInv.eval n
  hit : ∀ n, cut ≤ n →
    let U := Fin (dim.eval n) → Coefficients (fieldBits.eval n)
    Fintype.card (U × Transcript (coins.eval n)) ≤
      rhoInv.eval n * eventCount (U × Transcript (coins.eval n)) (fun p =>
        let ans : Transcript (slots.eval n) := fun j => answerBit (ask n p.1 p.2 (adv n) (modulus n) j)
        ∃ b : Fin (listSize.eval n),
          (listOut n p.1 p.2 (adv n) (modulus n) ans b).map (quotientValue (modulus n)) =
            some (MvPolynomial.eval (fun i => quotientValue (modulus n) (p.1 i)) (poly n)))

/-- Base low-degree polynomial encoding and embedding of a language `L` over
binary extension fields `𝔽_{2^(fieldBits n)}`. -/
structure WeakListBase (L : List Bool → Prop) where
  dim : Polynomial Nat
  deg : Polynomial Nat
  fieldBits : Polynomial Nat
  targets : Polynomial Nat
  advLen : Polynomial Nat
  modulus : ∀ n, Coefficients (fieldBits.eval n)
  cut : Nat
  posBits : ∀ n, cut ≤ n → 1 ≤ fieldBits.eval n
  irred : ∀ n, cut ≤ n → Irreducible (monicCandidate (fieldBits.eval n) (modulus n))
  poly : ∀ n, MvPolynomial (Fin (dim.eval n)) (Residue (modulus n))
  polyDeg : ∀ n, (poly n).totalDegree ≤ deg.eval n
  embAdv : ∀ n, Transcript (advLen.eval n)
  embTarget : ∀ n, Transcript n → Transcript (advLen.eval n) → Coefficients (fieldBits.eval n) →
    Fin (targets.eval n) → Fin (dim.eval n) → Coefficients (fieldBits.eval n)
  embCombine : ∀ n, Transcript n → Transcript (advLen.eval n) → Coefficients (fieldBits.eval n) →
    (Fin (targets.eval n) → Coefficients (fieldBits.eval n)) → Bool
  embTargetClocked :
    Writes
      (fun z : Σ n : Nat, Transcript n × Transcript (advLen.eval n) ×
          Coefficients (fieldBits.eval n) × Fin (targets.eval n) =>
        frame (List.ofFn z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (encField z.2.2.2.1) (unary z.2.2.2.2.val))))
      (fun z => encFieldVec (embTarget z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
  embCombineClocked :
    Tests
      (fun z : Σ n : Nat, Transcript n × Transcript (advLen.eval n) ×
          Coefficients (fieldBits.eval n) × (Fin (targets.eval n) → Coefficients (fieldBits.eval n)) =>
        frame (List.ofFn z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (encField z.2.2.2.1) (encFieldVec z.2.2.2.2))))
      (fun z => embCombine z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  embCorrect : ∀ n, cut ≤ n → ∀ (x : Transcript n)
      (vals : Fin (targets.eval n) → Coefficients (fieldBits.eval n)),
    (∀ m : Fin (targets.eval n),
      quotientValue (modulus n) (vals m) =
        MvPolynomial.eval (fun i => quotientValue (modulus n) (embTarget n x (embAdv n) (modulus n) m i))
          (poly n)) →
    embCombine n x (embAdv n) (modulus n) vals = BitOracleTime.characteristic L (List.ofFn x)

/-- Full L1 weak-list self-correction interface for a language `L` over `𝔽_{2^h}`. -/
structure WeakListInterface (L : List Bool → Prop) where
  base : WeakListBase L
  alg : WeakListAlgorithm base.dim base.fieldBits base.modulus base.cut base.poly
  fieldLarge : ∀ n, base.cut ≤ n →
    100000 * sudanJ (alg.listSize.eval n) (sudanD (base.deg.eval n)) (alg.rhoInv.eval n) ≤
      2 ^ (base.fieldBits.eval n) - 1

/-- Explicit polynomial-size advice-length and witness-length bounds accompanying L1. -/
def WeakListFieldLargeAt (deg fieldBits listSize rhoInv : Nat) : Prop :=
  100000 * sudanJ listSize (sudanD deg) rhoInv ≤ 2 ^ fieldBits - 1

/-- Concrete L1 per-length local decoder curve-sample count `J`, weighted degree `W`,
curve degree `D`, and Cantor–Zassenhaus rounds `t`. -/
def l1D (deg : Nat) : Nat := sudanD deg
def l1J (listSize deg rhoInv : Nat) : Nat := sudanJ listSize (sudanD deg) rhoInv
def l1W (listSize deg rhoInv : Nat) : Nat := sudanW (l1J listSize deg rhoInv) rhoInv
def l1CZ (listSize deg rhoInv : Nat) : Nat :=
  let D := l1D deg
  let W := l1W listSize deg rhoInv
  czRounds ((D + 1) * (W / D) ^ 2)

end NPOracle.WeakList
