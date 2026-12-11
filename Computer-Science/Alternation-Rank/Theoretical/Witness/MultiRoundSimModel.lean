import Theoretical.Machines.BitOracle.BitOracleTraceModel
import Theoretical.Machines.BitOracle.BitWriterModel
import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Witness.RandomCutClockModel
import Theoretical.Witness.WitnessBreakpointIntervalsModel
import Statement
import Mathlib.Data.Nat.Log

namespace NPOracle.MultiRoundSim

open BitEmit BitOracleTime

/-- A deterministic multi-round batch oracle protocol on inputs `A` with
internal state `State`. In each round `i < rounds a`, the entire batch
`batch a st` is produced before observing any oracle reply in that round. -/
structure Protocol (A State : Type) where
  rounds : A → Nat
  init : A → State
  batch : A → State → List (List Bool)
  step : A → State → List Bool → State
  finish : A → State → Bool

namespace Protocol

variable {A State : Type} (P : Protocol A State)

def run (P : Protocol A State) (O : List Bool → Bool) (a : A) : Nat → State
  | 0 => P.init a
  | i + 1 =>
    let st := run P O a i
    P.step a st ((P.batch a st).map O)

def roundBatch (O : List Bool → Bool) (a : A) (i : Nat) : List (List Bool) :=
  P.batch a (P.run O a i)

def batches (O : List Bool → Bool) (a : A) : List (List (List Bool)) :=
  (List.range (P.rounds a)).map (P.roundBatch O a)

def totalQueries (O : List Bool → Bool) (a : A) : Nat :=
  ((P.batches O a).map List.length).sum

def eval (O : List Bool → Bool) (a : A) : Bool :=
  P.finish a (P.run O a (P.rounds a))

abbrev RoundDomain : Type :=
  { z : A × Nat × State //
    z.2.1 < P.rounds z.1 ∧ ∃ O : List Bool → Bool, z.2.2 = P.run O z.1 z.2.1 }

abbrev StepDomain : Type :=
  { z : A × Nat × State × List Bool //
    z.2.1 < P.rounds z.1 ∧
    ∃ O : List Bool → Bool,
      z.2.2.1 = P.run O z.1 z.2.1 ∧ z.2.2.2 = (P.batch z.1 z.2.2.1).map O }

abbrev FinalDomain : Type :=
  { z : A × State // ∃ O : List Bool → Bool, z.2 = P.run O z.1 (P.rounds z.1) }

/-- Uniform polynomial-time realization of every stage of `P` under a given
state encoding and length cap valid on every oracle execution. -/
structure ClockedWith (encode : A → State → List Bool) (cap : A → Nat) (s : A → List Bool) : Prop where
  rounds : Counts s P.rounds
  capClock : Counts s cap
  init : Writes s (fun a => encode a (P.init a))
  bounded : ∀ O a i, i ≤ P.rounds a → (encode a (P.run O a i)).length ≤ cap a
  batch : Writes
    (fun z : P.RoundDomain => SATQueryCertificate.frame (s z.val.1) (encode z.val.1 z.val.2.2))
    (fun z => RawSATBatch.frameWords (P.batch z.val.1 z.val.2.2))
  step : Writes
    (fun z : P.StepDomain => SATQueryCertificate.frame
      (SATQueryCertificate.frame (s z.val.1) (encode z.val.1 z.val.2.2.1)) z.val.2.2.2)
    (fun z => encode z.val.1 (P.step z.val.1 z.val.2.2.1 z.val.2.2.2))
  finish : Tests
    (fun z : P.FinalDomain => SATQueryCertificate.frame (s z.val.1) (encode z.val.1 z.val.2))
    (fun z => P.finish z.val.1 z.val.2)

/-- Uniform polynomial-time realization of every stage of `P`. -/
def Clocked (s : A → List Bool) : Prop :=
  ∃ encode cap, P.ClockedWith encode cap s

/-- A single finite oracle Turing machine executing `P` in uniform polynomial
time across all inputs and all Boolean oracles, issuing precisely the
concatenated sequence of round batches in order. -/
def Simulates (M : Machine) (clock : Polynomial Nat) (s : A → List Bool) : Prop :=
  ∀ O : List Bool → Bool, ∃ out trace,
    TracedComputesIn M O clock out trace ∧
    ∀ a, trace (s a) = (P.batches O a).flatten ∧ out (s a) = [P.eval O a]

end Protocol

/-- Balanced batch size for the first of `r` remaining rounds with `m` queries. -/
def batchSize (r m : Nat) : Nat :=
  if r = 0 then 0 else m / r + if 0 < m % r then 1 else 0

/-- `min (balancedCapacity r m) cap`, computed iteratively without exceeding `cap`. -/
def cappedCapacity (cap : Nat) : Nat → Nat → Nat
  | 0, _ => min 1 cap
  | r + 1, m =>
    let k := batchSize (r + 1) m
    min ((k + 1) * cappedCapacity cap r (m - k)) cap

/-- Starting offset of subinterval `j` when splitting an interval of length
`len` as evenly as possible into `k + 1` contiguous pieces. -/
def splitOffset (len k j : Nat) : Nat :=
  j * (len / (k + 1)) + min j (len % (k + 1))

/-- Length of subinterval `j` in the balanced split of `len` into `k + 1` parts. -/
def chunkLen (len k j : Nat) : Nat :=
  splitOffset len k (j + 1) - splitOffset len k j

/-- Number of strictly interior split points in `[lo, lo + len)`. -/
def activeCount (len k : Nat) : Nat :=
  if 0 < len then min k (len - 1) else 0

/-- State of the balanced breakpoint-interval search over `[lo, lo + len)`. -/
structure SearchState where
  lo : Nat
  len : Nat
  remR : Nat
  remM : Nat
  deriving DecidableEq

/-- Shared multi-round balanced interval search over the breakpoints of `rot a`,
shared by both the Q2 (polynomial-rank) and Q3 (hidden-witness) simulators. -/
def breakpointProtocol {A : Type} (rounds calls : A → Nat)
    (rot : A → WitnessBreakpoint.Rotation) (query : A → Nat → List Bool)
    (offset : A → Bool) : Protocol A SearchState where
  rounds := rounds
  init a := ⟨0, (rot a).count + 1, rounds a, calls a⟩
  batch a st :=
    let k := batchSize st.remR st.remM
    List.ofFn fun j : Fin (activeCount st.len k) =>
      query a ((rot a).pick (st.lo + splitOffset st.len k (j.val + 1) - 1))
  step _ st replies :=
    let k := batchSize st.remR st.remM
    let yes := replies.count true
    ⟨st.lo + splitOffset st.len k yes, chunkLen st.len k yes, st.remR - 1, st.remM - k⟩
  finish a st :=
    Bool.xor (offset a) (Bool.xor ((rot a).prediction 0) (st.lo % 2 == 1))

/-- Effective change budget `K = min a (balancedCapacity r m - 1)`. -/
def rotK (a r m : Nat) : Nat := min a (balancedCapacity r m - 1)

/-- Cycle length for the rotated independent-set mask (`1` when `a = 0`). -/
def rotPeriod (a K : Nat) : Nat :=
  if a = 0 then 1 else if (a - K) % 2 = 0 then a else a + 1

/-- Even mask span covering `⌈(a - K) / 2⌉` alternating error positions. -/
def rotSpan (a K : Nat) : Nat :=
  if (a - K) % 2 = 0 then a - K else a - K + 1

/-- Minimum fair-bit block width covering `rotPeriod a K`. -/
def rotBits (a K : Nat) : Nat := Nat.clog 2 (rotPeriod a K)

/-- Exact optimal success probability `p*(a, K)` of Theorem Q2. -/
noncomputable def optimalSuccess (a K : Nat) : ℝ :=
  if a = 0 then 1
  else if (a - K) % 2 = 0 then ((a - (a - K) / 2 : Nat) : ℝ) / a
  else ((a + 1 - (a - K + 1) / 2 : Nat) : ℝ) / (a + 1)

def rotAt (a K : Nat) (hK : K ≤ a) (u : Fin (rotPeriod a K)) : WitnessBreakpoint.Rotation where
  a := a
  m := rotPeriod a K
  u := u.val
  d := rotSpan a K
  period := by
    unfold rotPeriod
    split
    · next h => exact .inr (by omega)
    · split
      · exact .inl rfl
      · exact .inr rfl
  offset := u.isLt
  span := by
    unfold rotPeriod rotSpan
    split
    · split <;> omega
    · split <;> omega
  even := by
    unfold rotSpan
    split <;> omega

private theorem rotPeriod_pos' (a K : Nat) : 0 < rotPeriod a K := by
  unfold rotPeriod
  split <;> [omega; split <;> omega]

/-- Rotation chosen by bounded rejection sampling on `t` blocks of `b` fair bits. -/
def sampleRotation (a K b t : Nat) (hK : K ≤ a) (hfit : rotPeriod a K ≤ 2 ^ b)
    (coins : Transcript (t * b)) : WitnessBreakpoint.Rotation :=
  let e := RandomCutSampling.binaryBlock (d := rotPeriod a K) (r := 2 ^ b - rotPeriod a K)
    (Nat.add_sub_of_le hfit)
  rotAt a K hK (RandomCutSampling.sample e ⟨0, rotPeriod_pos' a K⟩ t coins)

end NPOracle.MultiRoundSim
