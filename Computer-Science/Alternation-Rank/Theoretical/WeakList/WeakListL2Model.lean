import Theoretical.WeakList.WeakListL1Model
import Theoretical.Witness.MultiRoundSimModel

namespace NPOracle.WeakList

open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
  SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding
  BatchAdvice

/-! ### L2: Adaptive batched SAT-oracle protocols, certified trajectories, and predictors -/

/-- A uniform polynomial-time `R(n)`-round adaptive batched SAT-oracle protocol
evaluating a candidate field element in `𝔽_{2^(fieldBits n)}` on input
`(u, r)` (with binary field modulus `modulus n`). -/
structure BatchedSATProtocol
    (dim fieldBits : Polynomial Nat)
    (modulus : ∀ n, Coefficients (fieldBits.eval n)) where
  rounds : Polynomial Nat
  width : Nat → Nat → Nat
  widthBound : Polynomial Nat
  widthLe : ∀ n i, i < rounds.eval n → width n i ≤ widthBound.eval n
  widthClocked :
    Counts (fun z : Nat × Nat => frame (unary z.1) (unary z.2)) (fun z => width z.1 z.2)
  coins : Polynomial Nat
  stateCap : Polynomial Nat
  queryCap : Polynomial Nat
  init : ∀ n, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) →
    Transcript (coins.eval n) → Coefficients (fieldBits.eval n) → List Bool
  batchQuery : ∀ n, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) →
    Transcript (coins.eval n) → Coefficients (fieldBits.eval n) →
    ∀ i : Fin (rounds.eval n), List Bool → Fin (width n i.val) → List Bool
  step : ∀ n, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) →
    Transcript (coins.eval n) → Coefficients (fieldBits.eval n) →
    ∀ i : Fin (rounds.eval n), List Bool → Transcript (width n i.val) → List Bool
  finish : ∀ n, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) →
    Transcript (coins.eval n) → Coefficients (fieldBits.eval n) → List Bool →
    Coefficients (fieldBits.eval n)
  initLen : ∀ n u r m, (init n u r m).length ≤ stateCap.eval n
  stepLen : ∀ n u r m i st ans, st.length ≤ stateCap.eval n →
    (step n u r m i st ans).length ≤ stateCap.eval n
  queryLen : ∀ n u r m i st j, (batchQuery n u r m i st j).length ≤ queryCap.eval n
  initClocked :
    Writes
      (fun z : Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
          Transcript (coins.eval n) × Coefficients (fieldBits.eval n) =>
        frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1) (encField z.2.2.2))))
      (fun z => init z.1 z.2.1 z.2.2.1 z.2.2.2)
  batchQueryClocked :
    Writes
      (fun z : Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
          Transcript (coins.eval n) × Coefficients (fieldBits.eval n) ×
          (Σ i : Fin (rounds.eval n), {st : List Bool // st.length ≤ stateCap.eval n} × Fin (width n i.val)) =>
        frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (encField z.2.2.2.1) (frame (unary z.2.2.2.2.1.val)
            (frame z.2.2.2.2.2.1.1 (unary z.2.2.2.2.2.2.val)))))))
      (fun z => batchQuery z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1.1 z.2.2.2.2.2.2)
  stepClocked :
    Writes
      (fun z : Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
          Transcript (coins.eval n) × Coefficients (fieldBits.eval n) ×
          (Σ i : Fin (rounds.eval n), {st : List Bool // st.length ≤ stateCap.eval n} × Transcript (width n i.val)) =>
        frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (encField z.2.2.2.1) (frame (unary z.2.2.2.2.1.val)
            (frame z.2.2.2.2.2.1.1 (List.ofFn z.2.2.2.2.2.2)))))))
      (fun z => step z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1.1 z.2.2.2.2.2.2)
  finishClocked :
    Writes
      (fun z : Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
          Transcript (coins.eval n) × Coefficients (fieldBits.eval n) ×
          {st : List Bool // st.length ≤ stateCap.eval n} =>
        frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (encField z.2.2.2.1) z.2.2.2.2.1))))
      (fun z => encField (finish z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1))

namespace BatchedSATProtocol

variable {dim fieldBits : Polynomial Nat} {modulus : ∀ n, Coefficients (fieldBits.eval n)}
  (M : BatchedSATProtocol dim fieldBits modulus)

/-- Replay state after `k` rounds using claimed per-round answer transcripts. -/
def replayStateAux {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val)) : Nat → List Bool
  | 0 => M.init n u r m
  | k + 1 =>
    if hk : k < M.rounds.eval n then
      M.step n u r m ⟨k, hk⟩ (replayStateAux u r m claim k) (claim ⟨k, hk⟩)
    else replayStateAux u r m claim k

/-- Replay query at round `i`, slot `j` under claimed answers. -/
def replayQuery {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val))
    (i : Fin (M.rounds.eval n)) (j : Fin (M.width n i.val)) : List Bool :=
  M.batchQuery n u r m i (M.replayStateAux u r m claim i.val) j

/-- Final field element returned when replaying `claim`. -/
def replayOutput {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val)) :
    Coefficients (fieldBits.eval n) :=
  M.finish n u r m (M.replayStateAux u r m claim (M.rounds.eval n))

/-- Canonical state after `k` rounds against oracle `O`. -/
def canonicalStateAux (O : List Bool → Bool) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n)) : Nat → List Bool
  | 0 => M.init n u r m
  | k + 1 =>
    if hk : k < M.rounds.eval n then
      let st := canonicalStateAux O u r m k
      M.step n u r m ⟨k, hk⟩ st (fun j => O (M.batchQuery n u r m ⟨k, hk⟩ st j))
    else canonicalStateAux O u r m k

/-- Canonical per-round oracle answers against `O`. -/
def canonicalAnswers (O : List Bool → Bool) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (i : Fin (M.rounds.eval n)) : Transcript (M.width n i.val) :=
  fun j => O (M.batchQuery n u r m i (M.canonicalStateAux O u r m i.val) j)

/-- Canonical YES-count vector `C(u, r)` (per-round number of `true` oracle replies). -/
def canonicalCounts (O : List Bool → Bool) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (i : Fin (M.rounds.eval n)) : Nat :=
  countBits (M.canonicalAnswers O u r m i)

/-- Canonical output field element against `O`. -/
def canonicalOutput (O : List Bool → Bool) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n)) :
    Coefficients (fieldBits.eval n) :=
  M.finish n u r m (M.canonicalStateAux O u r m (M.rounds.eval n))

/-- A claimed transcript is certified with respect to `O` if every position claimed
to be `true` is genuinely answered `true` by `O` (equivalent to possessing a valid
SAT assignment when `O = answerBit`). -/
def IsCertified (O : List Bool → Bool) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val)) : Prop :=
  ∀ (i : Fin (M.rounds.eval n)) (j : Fin (M.width n i.val)),
    claim i j = true → O (M.replayQuery u r m claim i j) = true

/-- Claimed YES-count vector of a transcript `claim`. -/
def claimCounts {n : Nat}
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val))
    (i : Fin (M.rounds.eval n)) : Nat :=
  countBits (claim i)

/-- Bridge to `MultiRoundSim.Protocol` extracting a chosen bit of `finish`. -/
def toMultiRoundProtocol (pickBit : ∀ n, Fin (fieldBits.eval n)) :
    MultiRoundSim.Protocol
      (Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) × Transcript (M.coins.eval n))
      (Nat × List Bool) where
  rounds a := M.rounds.eval a.1
  init a := (0, M.init a.1 a.2.1 a.2.2 (modulus a.1))
  batch a st :=
    if hi : st.1 < M.rounds.eval a.1 then
      List.ofFn fun j => M.batchQuery a.1 a.2.1 a.2.2 (modulus a.1) ⟨st.1, hi⟩ st.2 j
    else []
  step a st replies :=
    if hi : st.1 < M.rounds.eval a.1 then
      (st.1 + 1, M.step a.1 a.2.1 a.2.2 (modulus a.1) ⟨st.1, hi⟩ st.2
        (fun j => replies[j.val]?.getD false))
    else (st.1 + 1, st.2)
  finish a st :=
    vectorCode (fieldBits.eval a.1)
      (M.finish a.1 a.2.1 a.2.2 (modulus a.1) st.2) (pickBit a.1)

end BatchedSATProtocol

/-- Strict lexicographic order on length-`R` natural-number count vectors. -/
def LexLt {R : Nat} (a b : Fin R → Nat) : Prop :=
  ∃ i : Fin R, (∀ i' : Fin R, i' < i → a i' = b i') ∧ a i < b i

/-- Weak lexicographic order on length-`R` natural-number count vectors. -/
def LexLe {R : Nat} (a b : Fin R → Nat) : Prop :=
  a = b ∨ LexLt a b

/-- Fixed-width thermometer encoding of a count vector `c : Fin R → Fin (W + 1)`
as `R * W` bits (block `i` has `c i` ones followed by zeros). -/
def encCountVec (W : Nat) {R : Nat} (c : Fin R → Fin (W + 1)) : List Bool :=
  encVec fun i => List.ofFn fun j : Fin W => decide (j.val < (c i).val)

/-- Decode a packed `R * W`-bit thermometer word back to `Fin R → Fin (W + 1)`. -/
def decCountVec (R W : Nat) (t : Transcript (R * W)) : Fin R → Fin (W + 1) :=
  fun i => ⟨countBits (AdaptiveSATBlocks.readTable t i), by
    rw [countBits, List.sum_ofFn]
    have h : (Finset.univ.filter fun j : Fin W => AdaptiveSATBlocks.readTable t i j = true).card ≤ W :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    simpa [List.sum_ofFn] using Nat.lt_succ_of_le h⟩

/-- Wire encoding for the `NP` language `CertExistsLang M` (padded fixed-width blocks
after `unary n`, allowing uniform polynomial-time parsing and equality checking). -/
def certExistsWord {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (c : Fin (M.rounds.eval n) → Fin (M.widthBound.eval n + 1)) : List Bool :=
  unary n ++ encFieldVec u ++ List.ofFn r ++ encField m ++ encCountVec (M.widthBound.eval n) c

/-- `E_b`: existence of a SAT-certified transcript with YES-count vector `c`. -/
def CertExistsLang {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) (w : List Bool) : Prop :=
  ∃ (n : Nat) (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (c : Fin (M.rounds.eval n) → Fin (M.widthBound.eval n + 1))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val)),
    w = certExistsWord M u r m c ∧
    M.IsCertified answerBit u r m claim ∧
    ∀ i : Fin (M.rounds.eval n), M.claimCounts claim i = (c i).val

/-- Wire encoding for the `NP` language `CertBitLang M`. -/
def certBitWord {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (c : Fin (M.rounds.eval n) → Fin (M.widthBound.eval n + 1))
    (bitIdx : Fin (fieldBits.eval n)) : List Bool :=
  certExistsWord M u r m c ++ unary bitIdx.val

/-- `B_{b, j}`: existence of a SAT-certified transcript with YES-count vector `c`
whose output bit `j` is `true`. -/
def CertBitLang {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) (w : List Bool) : Prop :=
  ∃ (n : Nat) (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (c : Fin (M.rounds.eval n) → Fin (M.widthBound.eval n + 1))
    (bitIdx : Fin (fieldBits.eval n))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val)),
    w = certBitWord M u r m c bitIdx ∧
    M.IsCertified answerBit u r m claim ∧
    (∀ i : Fin (M.rounds.eval n), M.claimCounts claim i = (c i).val) ∧
    vectorCode (fieldBits.eval n) (M.replayOutput u r m claim) bitIdx = true

/-- A (possibly advised) polynomial-time trajectory predictor outputting at most
`listSize n` candidate per-round YES-count vectors. Set `advLen = 0` for a
uniform (advice-free) predictor. -/
structure TrajectoryPredictor
    {dim fieldBits : Polynomial Nat} {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) where
  listSize : Polynomial Nat
  advLen : Polynomial Nat
  adv : ∀ n, Transcript (advLen.eval n)
  predict : ∀ n, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) →
    Transcript (M.coins.eval n) → Transcript (advLen.eval n) →
    Coefficients (fieldBits.eval n) →
    Fin (listSize.eval n) → Fin (M.rounds.eval n) → Fin (M.widthBound.eval n + 1)
  predictClocked :
    Counts
      (fun z : Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
          Transcript (M.coins.eval n) × Transcript (advLen.eval n) ×
          Coefficients (fieldBits.eval n) × Fin (listSize.eval n) × Fin (M.rounds.eval n) =>
        frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1)
            (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val)))))))
      (fun z => (predict z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2).val)

/-- Joint event that `M^{SAT}(u; r)` evaluates `poly n` at `u` AND `P` predicts
the canonical YES-count vector `C(u, r)` within its candidate list. -/
def JointPredictHit
    {dim fieldBits : Polynomial Nat} {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (poly : ∀ n, MvPolynomial (Fin (dim.eval n)) (Residue (modulus n)))
    (M : BatchedSATProtocol dim fieldBits modulus)
    (P : TrajectoryPredictor M) (n : Nat)
    (p : (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) × Transcript (M.coins.eval n)) : Prop :=
  quotientValue (modulus n) (M.canonicalOutput answerBit p.1 p.2 (modulus n)) =
      MvPolynomial.eval (fun i => quotientValue (modulus n) (p.1 i)) (poly n) ∧
  ∃ b : Fin (P.listSize.eval n), ∀ i : Fin (M.rounds.eval n),
    (P.predict n p.1 p.2 (P.adv n) (modulus n) b i).val =
      M.canonicalCounts answerBit p.1 p.2 (modulus n) i

/-- Number of `(u, r)` pairs at length `n` achieving `JointPredictHit`. -/
noncomputable def jointPredictCount
    {dim fieldBits : Polynomial Nat} {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (poly : ∀ n, MvPolynomial (Fin (dim.eval n)) (Residue (modulus n)))
    (M : BatchedSATProtocol dim fieldBits modulus)
    (P : TrajectoryPredictor M) (n : Nat) : Nat :=
  eventCount ((Fin (dim.eval n) → Coefficients (fieldBits.eval n)) × Transcript (M.coins.eval n))
    (JointPredictHit poly M P n)

/-- Product of `width n i + 1` over all rounds `i < rounds n` (total number of
possible YES-count vectors). -/
def countVectorProduct {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) (n : Nat) : Nat :=
  ∏ i : Fin (M.rounds.eval n), (M.width n i.val + 1)

/-- Mixed-radix enumeration of count vectors `idx ↦ c` given per-round moduli `w_i + 1`. -/
def mixedRadixSuffixProd (w : Nat → Nat) (R k : Nat) : Nat :=
  ∏ i : Fin (R - k), (w (k + i.val) + 1)

/-- Single coordinate `i` of mixed-radix decoding of `idx`. -/
def mixedRadixDigit (w : Nat → Nat) (R i idx : Nat) : Nat :=
  (idx / mixedRadixSuffixProd w R (i + 1)) % (w i + 1)

end NPOracle.WeakList
