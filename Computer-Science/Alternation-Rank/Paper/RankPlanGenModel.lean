import Theoretical.Witness.RankCutPlanModel
import Theoretical.Machines.SAT.RawSATBatchModel

namespace NPOracle.RankPlanGen

open RankTruncation RankCutPlan ThresholdEncoding SATQueryCertificate RawSATBatch

/-- First-round query allocation in a balanced `r`-round split of `m` queries. -/
def batchSize (r m : Nat) : Nat :=
  if r = 0 then 0 else m / r + if 0 < m % r then 1 else 0

/-- Query allocation for round `t` in the balanced `r`-round split of `m` queries. -/
def roundBudget (r m t : Nat) : Nat :=
  if t < r then m / r + if t < m % r then 1 else 0 else 0

/-- Total queries issued across all `r` rounds of the balanced schedule. -/
def totalBudget (r m : Nat) : Nat :=
  if r = 0 then 0 else m

/-- Cumulative number of queries issued strictly before round `t` (`t ≤ r`). -/
def prefixBudget (r m t : Nat) : Nat :=
  if r = 0 then 0 else t * (m / r) + min t (m % r)

/-- Explicit balanced batch-size schedule `[k₀, ..., k_{r-1}]`. -/
def schedule (r m : Nat) : List Nat :=
  (List.range r).map (roundBudget r m)

/-- Self-delimiting unary encoding of a schedule of natural numbers. -/
def encodeSchedule (xs : List Nat) : List Bool :=
  unary xs.length ++ xs.flatMap unary

/-- Starting offset of subinterval `j` when splitting length `len` evenly into
`k + 1` contiguous subintervals. Every value stays within `0 .. len`. -/
def offset (len k j : Nat) : Nat :=
  j * (len / (k + 1)) + min j (len % (k + 1))

/-- Length of subinterval `j` in the balanced `(k + 1)`-way split of `len`. -/
def chunkLen (len k j : Nat) : Nat :=
  len / (k + 1) + if j < len % (k + 1) then 1 else 0

/-- The `j`-th threshold cut (`0 ≤ j < k`) dividing `[lo, lo + len)` into `k + 1` chunks. -/
def cut (lo len k j : Nat) : Nat :=
  lo + offset len k (j + 1)

/-- Overflow-free decision procedure for `len ≤ balancedCapacity r m`, replacing
exponential capacity multiplication with repeated ceiling division. -/
def fitsBudget : Nat → Nat → Nat → Bool
  | len, 0, _ => decide (len ≤ 1)
  | len, r + 1, m =>
    let k := batchSize (r + 1) m
    fitsBudget ((len + k) / (k + 1)) r (m - k)

/-- Minimum total query budget `m_r^* = min {m | a + 1 ≤ balancedCapacity r m}`
for rank bound `a` and round budget `r ≥ 1` (and `0` when `a = 0`). -/
def minBudget (a r : Nat) : Nat :=
  ∑ m : Fin a, if !fitsBudget (a + 1) (min r a) m.val then 1 else 0

/-- Search state tracking the active half-open rank interval `[lo, lo + len)`
together with the remaining round and query budgets. -/
structure State where
  lo : Nat
  len : Nat
  rounds : Nat
  budget : Nat
  deriving DecidableEq

def initState (a r m : Nat) : State :=
  ⟨0, a + 1, r, m⟩

def State.batch (st : State) : Nat :=
  batchSize st.rounds st.budget

def State.cut (st : State) (j : Nat) : Nat :=
  RankPlanGen.cut st.lo st.len st.batch j

def State.cuts (st : State) : List Nat :=
  (List.range st.batch).map st.cut

def thresholdQuery (word : List Bool) (c : Nat) : List Bool :=
  unary c ++ word

def State.queries (st : State) (word : List Bool) : List (List Bool) :=
  st.cuts.map (thresholdQuery word)

def State.encodeBatch (st : State) (word : List Bool) : List Bool :=
  frameWords (st.queries word)

/-- Advance the search state using the index `idx` of the selected subinterval
(clamped to `0 .. st.batch`). -/
def State.advance (st : State) (idx : Nat) : State :=
  if st.rounds = 0 then st
  else
    let k := st.batch
    let i := min idx k
    ⟨st.lo + offset st.len k i, chunkLen st.len k i, st.rounds - 1, st.budget - k⟩

/-- Advance the search state from the batch of Boolean replies to `st.cuts`. -/
def State.step (st : State) (answers : List Bool) : State :=
  st.advance ((answers.take st.batch).count true)

def State.oracleReplies (st : State) (oracle : Nat → Bool) : List Bool :=
  st.cuts.map oracle

/-- Run `t` rounds of the explicit balanced search against a threshold oracle. -/
def run (oracle : Nat → Bool) : Nat → State → State
  | 0, st => st
  | t + 1, st =>
    let prev := run oracle t st
    prev.step (prev.oracleReplies oracle)

/-- Run `t` rounds of the search using explicitly supplied per-round reply lists. -/
def runTranscript (resp : Nat → List Bool) : Nat → State → State
  | 0, st => st
  | t + 1, st => (runTranscript resp t st).step (resp t)

/-- Run `t` rounds reading round `i`'s replies from slice
`[prefixBudget r m i, prefixBudget r m i + roundBudget r m i)` of `bits`. -/
def runFlat (a r m : Nat) (bits : List Bool) (t : Nat) : State :=
  runTranscript (fun i => (bits.drop (prefixBudget r m i)).take (roundBudget r m i)) t (initState a r m)

abbrev ScheduleTranscript (r m : Nat) :=
  (t : Fin r) → Transcript (roundBudget r m t.val)

def encodeTranscript {r m : Nat} (resp : ScheduleTranscript r m) : List Bool :=
  (List.finRange r).flatMap fun t => List.ofFn (resp t)

/-- Transcript collected across all `r` rounds when interacting with `oracle`. -/
def oracleTranscript (a r m : Nat) (oracle : Nat → Bool) : ScheduleTranscript r m :=
  fun t j => oracle ((run oracle t.val (initState a r m)).cut j.val)

/-- Flattened transcript of all `totalBudget r m` replies across `r` rounds. -/
def oracleTranscriptFlat (a r m : Nat) (oracle : Nat → Bool) : Transcript (totalBudget r m) :=
  fun i => (encodeTranscript (oracleTranscript a r m oracle))[i.val]?.getD false

/-- Flattened prefix of replies collected strictly before round `t`. -/
def oraclePast (a r m : Nat) (oracle : Nat → Bool) (t : Nat) : Transcript (prefixBudget r m t) :=
  fun i => (encodeTranscript (oracleTranscript a r m oracle))[i.val]?.getD false

/-- Parity decision produced once the active interval has collapsed to `[lo, lo + 1)`. -/
def decideParity (bottom : Bool) (st : State) : Bool :=
  Bool.xor bottom (st.lo % 2 == 1)

/-- Monotone threshold predicate `c ≤ i` on `Fin (a + 1)`. -/
def cutTest (a c : Nat) : RankCutPlan.Test a where
  answer i := decide (c ≤ i.val)
  preserves _ _ h hi := decide_eq_true (Nat.le_trans (of_decide_eq_true hi) h)

/-- Constructive extraction of the threshold cut of any monotone test on `Fin (a + 1)`. -/
def canonicalCut (a : Nat) (q : RankCutPlan.Test a) : Nat :=
  ∑ i : Fin (a + 1), if q.answer i then 0 else 1

/-- Explicit `MonotoneBatchPlan` produced by the balanced splitting rule, without
nonconstructive choice or exponential intermediate capacity values. -/
def buildPlanFrom (a lo len : Nat) (bottom : Bool) : (r m : Nat) → RankCutPlan.Plan a r m
  | 0, _ => .stop (Bool.xor bottom (lo % 2 == 1))
  | r + 1, m =>
    let k := batchSize (r + 1) m
    let qs : List (RankCutPlan.Test a) := (List.range k).map fun j => cutTest a (cut lo len k j)
    have hlen : qs.length = k := by simp [qs]
    have hk : k ≤ m := by
      dsimp only [k, batchSize]
      rw [ite_eq_right (Nat.succ_ne_zero r)]
      have hdm := Nat.div_add_mod m (r + 1)
      cases r with
      | zero => simp [Nat.mod_one]
      | succ r' =>
        have h2 : 2 * (m / (r' + 2)) ≤ (r' + 2) * (m / (r' + 2)) :=
          Nat.mul_le_mul_right _ (by omega)
        change m / (r' + 2) + (if 0 < m % (r' + 2) then 1 else 0) ≤ m
        have hdm' : (r' + 2) * (m / (r' + 2)) + m % (r' + 2) = m := hdm
        split <;> omega
    have hsum : qs.length + (m - k) = m := by omega
    hsum ▸ .batch qs fun answers =>
      let idx := min ((answers.take k).count true) k
      buildPlanFrom a (lo + offset len k idx) (chunkLen len k idx) bottom r (m - k)

def buildPlan (a r m : Nat) (bottom : Bool) : RankCutPlan.Plan a r m :=
  buildPlanFrom a 0 (a + 1) bottom r m

/-- Unary serialization of a search state. -/
def encodeState (st : State) : List Bool :=
  unary st.lo ++ unary st.len ++ unary st.rounds ++ unary st.budget

/-- Encoded input for a single state-transition evaluation. -/
def stepInput (st : State) (answers : List Bool) : List Bool :=
  encodeState st ++ answers

/-- Encoded input `(word, a, r, m, bits)` for uniform trace and decision machines. -/
def traceInput (word : List Bool) (a r m : Nat) (bits : List Bool) : List Bool :=
  frame word (unary a ++ unary r ++ unary m ++ bits)

/-- Encoded input `(j, t, word, a, r, m, bits)` for uniform round-`t`, slot-`j` query generation. -/
def slotInput (word : List Bool) (a r m : Nat) (bits : List Bool) (t j : Nat) : List Bool :=
  unary j ++ unary t ++ traceInput word a r m bits

/-- Encoded input `(t, word, a, r, m, bits)` for uniform round-`t` batch generation. -/
def roundInput (word : List Bool) (a r m : Nat) (bits : List Bool) (t : Nat) : List Bool :=
  unary t ++ traceInput word a r m bits

/-- Encoded parameter pair `(a, r)` in unary. -/
def pairInput (a r : Nat) : List Bool :=
  unary a ++ unary r

/-- Encoded quadruple `(lo, len, k, j)` in unary for single-cut evaluation. -/
def cutInput (lo len k j : Nat) : List Bool :=
  unary lo ++ unary len ++ unary k ++ unary j

/-- Fixed-width circuit header for parameters `(n, a, r, m)`. -/
def fixedHeader (n a r m : Nat) : List Bool :=
  unary n ++ unary a ++ unary r ++ unary m

/-- Fixed-width circuit header followed by a raw bit string `word` of length `n`
and an unframed flat transcript `bits`. -/
def fixedTraceInput (a r m : Nat) (word bits : List Bool) : List Bool :=
  fixedHeader word.length a r m ++ word ++ bits

/-- Fixed-width circuit header for round `t`. -/
def fixedRoundHeader (n a r m t : Nat) : List Bool :=
  unary t ++ fixedHeader n a r m

/-- Fixed-width circuit header for round `t` followed by `word` and `past`. -/
def fixedRoundInput (a r m t : Nat) (word past : List Bool) : List Bool :=
  unary t ++ fixedTraceInput a r m word past

/-- Fixed-width circuit header for round `t`, slot `j`. -/
def fixedSlotHeader (n a r m t j : Nat) : List Bool :=
  unary j ++ fixedRoundHeader n a r m t

/-- Fixed-width circuit header for round `t`, slot `j` followed by `word` and `past`. -/
def fixedSlotInput (a r m t j : Nat) (word past : List Bool) : List Bool :=
  unary j ++ fixedRoundInput a r m t word past

end NPOracle.RankPlanGen
