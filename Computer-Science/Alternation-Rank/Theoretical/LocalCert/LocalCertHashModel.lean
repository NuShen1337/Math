import Theoretical.Hierarchy.H2.H2LownessModel
import Mathlib.Data.Nat.Log

open scoped BigOperators

namespace NPOracle.LocalCert

open BitEmit SATQueryCertificate RawSATBatch ThresholdEncoding
  AdaptiveSATBlocks BinaryResidue H2Lowness

/-- LSB-first `n`-bit binary encoding of a natural number (definitionally equal to
`ProjectionBucket.lowBits`). -/
def natLowBits (n x : Nat) : List Bool :=
  List.ofFn fun i : Fin n => x.testBit i.val

/-- Natural number decoded from an LSB-first `n`-bit transcript. -/
def fromBits {n : Nat} (bs : Transcript n) : Nat :=
  ∑ i : Fin n, if bs i then 2 ^ i.val else 0

/-- `𝔽₂` inner product of two length-`ℓ` bit transcripts. -/
def xorDot {ℓ : Nat} (u x : Transcript ℓ) : Bool :=
  decide ((∑ j : Fin ℓ, if u j && x j then 1 else 0) % 2 = 1)

/-- Pairwise-independent affine hash `h_{A, b}(x) = b ⊕ A x` over `𝔽₂`. -/
def affineHash {k ℓ : Nat} (A : Transcript (k * ℓ)) (b : Transcript k)
    (x : Transcript ℓ) : Transcript k :=
  fun i => Bool.xor (b i) (xorDot (readTable A i) x)

/-- Direct-product exponent `c = 64 * εDen` for Goldwasser–Sipser gap amplification
(`(1 + 1 / εDen)^c ≥ 65 ≥ 64` by Bernoulli's inequality). -/
def gs86Exp (εDen : Nat) : Nat := 64 * εDen

/-- Direct-product ambient dimension `d = c * ℓ`. -/
def gs86Dim (ℓ εDen : Nat) : Nat := gs86Exp εDen * ℓ

/-- Target hash output length `k = min (⌊log₂(M^c)⌋ - 2) d`, so `4 ≤ M^c / 2^k < 8`
whenever `8 ≤ M ≤ 2^ℓ` and `1 ≤ εDen`. -/
def gs86HashBits (ℓ εDen M : Nat) : Nat :=
  min (Nat.log2 (M ^ gs86Exp εDen) - 2) (gs86Dim ℓ εDen)

/-- Padded coin length per GS86 trial. -/
def gs86TrialCoins (ℓ εDen : Nat) : Nat :=
  let d := gs86Dim ℓ εDen
  d * d + d

/-- Padded Merlin proof length per GS86 trial (`7 * ℓ` for direct enumeration when `M < 8`,
plus `d` for a preimage of `0` in `S^c` when `M ≥ 8`). -/
def gs86TrialProof (ℓ εDen : Nat) : Nat :=
  7 * ℓ + gs86Dim ℓ εDen

/-- One single-trial Goldwasser–Sipser (GS86) approximate set-size lower bound verifier.
For `M < 8`, checks `M` explicit pairwise-distinct elements of `mem`.
For `8 ≤ M ≤ 2^ℓ`, hashes `S^c` to `k` bits via an affine `𝔽₂` hash and checks a `0`-preimage.
For `M > 2^ℓ`, rejects immediately. -/
def gs86Trial (ℓ εDen M : Nat) (mem : Transcript ℓ → Bool)
    (coins : Transcript (gs86TrialCoins ℓ εDen))
    (proof : Transcript (gs86TrialProof ℓ εDen)) : Bool :=
  let d := gs86Dim ℓ εDen
  let pr := readPair (m := 7 * ℓ) (n := d) proof
  if hsmall : M < 8 then
    (List.ofFn fun i : Fin M =>
      let wi := readTable (m := 7) (n := ℓ) pr.1 ⟨i.val, by omega⟩
      mem wi && (List.ofFn fun j : Fin M =>
        decide (i.val = j.val) ||
          decide (List.ofFn wi ≠ List.ofFn
            (readTable (m := 7) (n := ℓ) pr.1 ⟨j.val, by omega⟩))).all id).all id
  else if M ≤ 2 ^ ℓ then
    let k := gs86HashBits ℓ εDen M
    let hk : k ≤ d := Nat.min_le_right _ _
    let sp := readPair (m := d * d) (n := d) coins
    let A : Transcript (k * d) := padCoinPrefix (Nat.mul_le_mul_right d hk) sp.1
    let b : Transcript k := padCoinPrefix hk sp.2
    let y : Transcript d := pr.2
    (List.ofFn fun i : Fin (gs86Exp εDen) => mem (readTable (m := gs86Exp εDen) (n := ℓ) y i)).all id &&
      (List.ofFn fun i : Fin k => !(affineHash A b y i)).all id
  else
    false

/-- Half-repetition count achieving error `≤ (8/9)^rep ≤ 1 / δInv` for `1 ≤ δInv`. -/
def gs86Rep (δInv : Nat) : Nat := 6 * Nat.clog 2 (δInv + 1)

/-- Total coin length of amplified GS86 verifier. -/
def gs86Coins (ℓ εDen δInv : Nat) : Nat := 2 * gs86Rep δInv * gs86TrialCoins ℓ εDen

/-- Total Merlin proof length of amplified GS86 verifier. -/
def gs86Proof (ℓ εDen δInv : Nat) : Nat := 2 * gs86Rep δInv * gs86TrialProof ℓ εDen

/-- Amplified Goldwasser–Sipser (GS86) approximate set-size lower bound verifier:
distinguishes `|S| ≥ M` from `(εDen + 1) * |S| < εDen * M` with error `≤ 1 / δInv`
whenever `1 ≤ εDen` and `1 ≤ δInv`. -/
def gs86Check (ℓ εDen δInv M : Nat) (mem : Transcript ℓ → Bool)
    (coins : Transcript (gs86Coins ℓ εDen δInv))
    (proof : Transcript (gs86Proof ℓ εDen δInv)) : Bool :=
  decide (gs86Rep δInv < ∑ t : Fin (2 * gs86Rep δInv),
    if gs86Trial ℓ εDen M mem (readTable coins t) (readTable proof t) then 1 else 0)

/-- Witness set size `N(t) = |{w ∈ {0, 1}^{witLen |t|} : ver t w = true}|` (§B.2.2). -/
noncomputable def witCount (witLen : Nat → Nat) (ver : List Bool → List Bool → Bool)
    (t : List Bool) : Nat :=
  eventCount (Transcript (witLen t.length)) (fun w => ver t (List.ofFn w) = true)

/-- Answer-conditioned witness count
`N_b(z) = |{w ∈ W_{ctx z} : outBit z w = b}|` (§B.2.2). -/
noncomputable def answerWitCount (ctx : List Bool → List Bool) (witLen : Nat → Nat)
    (ver outBit : List Bool → List Bool → Bool) (z : List Bool) (b : Bool) : Nat :=
  eventCount (Transcript (witLen (ctx z).length))
    (fun w => ver (ctx z) (List.ofFn w) = true ∧ outBit z (List.ofFn w) = b)

/-- Domain of inputs to an approximate upper-bound `AM` verifier (`§B.2.3`). -/
abbrev UpperBoundInput (witLen : Nat → Nat) (coins proof : Nat → Nat → Nat) :=
  Σ p : {q : List Bool × Nat × Nat // q.2.1 ≤ 2 ^ witLen q.1.length},
    Transcript (coins p.val.1.length p.val.2.2) × Transcript (proof p.val.1.length p.val.2.2)

/-- Framed bit encoding of an `ApproxUpperBoundAM` verifier input. -/
def upperBoundWord {witLen : Nat → Nat} {coins proof : Nat → Nat → Nat}
    (a : UpperBoundInput witLen coins proof) : List Bool :=
  let t := a.1.val.1
  let U := a.1.val.2.1
  let εDen := a.1.val.2.2
  frame t (frame (unary εDen)
    (frame (natLowBits (witLen t.length + 1) U)
      (frame (List.ofFn a.2.1) (List.ofFn a.2.2))))

/-- Uniform polynomial-time `AM` protocol for certifying approximate witness-set size
upper bounds `N(t) ≤ U` vs `N(t) > (1 + 1 / εDen) * U` on good contexts (§B.2.3).
Error is bounded by `1/3` and amplified to `1 / δInv` by `approxUpperBound_amplify`. -/
structure ApproxUpperBoundAM (witLen : Nat → Nat) (ver : List Bool → List Bool → Bool)
    (GoodCtx : List Bool → Prop) where
  coins : Nat → Nat → Nat
  proof : Nat → Nat → Nat
  check : (t : List Bool) → (U εDen : Nat) →
    Transcript (coins t.length εDen) → Transcript (proof t.length εDen) → Bool
  coins_counts : Counts (fun a : List Bool × Nat => frame a.1 (unary a.2))
    (fun a => coins a.1.length a.2)
  proof_counts : Counts (fun a : List Bool × Nat => frame a.1 (unary a.2))
    (fun a => proof a.1.length a.2)
  check_tests : Tests (upperBoundWord (witLen := witLen) (coins := coins) (proof := proof))
    (fun a => check a.1.val.1 a.1.val.2.1 a.1.val.2.2 a.2.1 a.2.2)
  complete : ∀ (t : List Bool), GoodCtx t → ∀ (U εDen : Nat),
    4 ≤ εDen → 1 ≤ U → U ≤ 2 ^ witLen t.length →
    witCount witLen ver t ≤ U →
    3 * eventCount (Transcript (coins t.length εDen))
      (fun r => ¬ ∃ y, check t U εDen r y = true) ≤
      Fintype.card (Transcript (coins t.length εDen))
  sound : ∀ (t : List Bool), GoodCtx t → ∀ (U εDen : Nat),
    4 ≤ εDen → 1 ≤ U → U ≤ 2 ^ witLen t.length →
    (εDen + 1) * U < εDen * witCount witLen ver t →
    3 * eventCount (Transcript (coins t.length εDen))
      (fun r => ∃ y, check t U εDen r y = true) ≤
      Fintype.card (Transcript (coins t.length εDen))

namespace ApproxUpperBoundAM

variable {witLen : Nat → Nat} {ver : List Bool → List Bool → Bool} {GoodCtx : List Bool → Prop}

def ampCoins (P : ApproxUpperBoundAM witLen ver GoodCtx) (tLen εDen δInv : Nat) : Nat :=
  2 * gs86Rep δInv * P.coins tLen εDen

def ampProof (P : ApproxUpperBoundAM witLen ver GoodCtx) (tLen εDen δInv : Nat) : Nat :=
  2 * gs86Rep δInv * P.proof tLen εDen

/-- Majority-amplified approximate upper-bound verifier with error `≤ 1 / δInv`. -/
def ampCheck (P : ApproxUpperBoundAM witLen ver GoodCtx) (t : List Bool) (U εDen δInv : Nat)
    (coins : Transcript (P.ampCoins t.length εDen δInv))
    (proof : Transcript (P.ampProof t.length εDen δInv)) : Bool :=
  decide (gs86Rep δInv < ∑ i : Fin (2 * gs86Rep δInv),
    if P.check t U εDen (readTable coins i) (readTable proof i) then 1 else 0)

end ApproxUpperBoundAM

end NPOracle.LocalCert
