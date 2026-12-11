import Theoretical.Witness.MultiRoundSimModel
import Theoretical.Witness.WitnessBreakpointModel

namespace NPOracle.Q3Simulator

open MultiRoundSim WitnessBreakpoint

/-- Last output bit of a length-`q` transcript (`false` when `q = 0`). -/
def lastBit (q : Nat) (v : Transcript q) : Bool :=
  if h : 0 < q then v ⟨q - 1, by omega⟩ else false

/-- Maximum alternation rank `A = 2^q - 1` of the complete-negative graph `G^-_q`. -/
abbrev maxRank (q : Nat) : Nat := 2 ^ q - 1

/-- Effective change budget `K = min (2^q - 1) (balancedCapacity r m - 1)`. -/
abbrev budgetK (q r m : Nat) : Nat := rotK (maxRank q) r m

/-- Input tuple `(q, w, r, m, t, coins)` to the Q3 multi-round simulator, where
`q` is the transcript length, `w` is the hidden-witness bit length, `r` is the
round budget, `m` is the total query budget, and `t` is the rejection-sampling
repetition count. -/
structure Input where
  q : Nat
  w : Nat
  r : Nat
  m : Nat
  t : Nat
  coins : Transcript (t * q)

/-- Unary-encoded parameters followed by the `t * q` fair coin bits. -/
def encodeInput (z : Input) : List Bool :=
  ThresholdEncoding.unary z.q ++ ThresholdEncoding.unary z.w ++
    ThresholdEncoding.unary z.r ++ ThresholdEncoding.unary z.m ++
    ThresholdEncoding.unary z.t ++ List.ofFn z.coins

/-- Self-delimiting encoding of a Q3 threshold query `(q, w, cut)`. -/
def encodeQuery {q : Nat} (w : Nat) (cut : Transcript q) : List Bool :=
  ThresholdEncoding.unary q ++ ThresholdEncoding.unary w ++ List.ofFn cut

/-- The `NP^O` threshold language associated with a base oracle `O`, matching
`WitnessBreakpoint.query q w (binaryValue cut)` via `WitnessBreakpoint.allowed`. -/
def thresholdLanguage (O : OracleDiagonal.Oracle) (word : List Bool) : Prop :=
  ∃ (q w : Nat) (cut : Transcript q) (br : List (OracleDiagonal.Word × Bool)),
    word = encodeQuery w cut ∧ allowed q w (binaryValue cut) br ∧
    ∀ test ∈ br, O test.1 = test.2

private theorem q3Period_le (q r m : Nat) : rotPeriod (maxRank q) (budgetK q r m) ≤ 2 ^ q := by
  have hp : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  unfold rotPeriod maxRank
  split <;> [omega; split <;> omega]

/-- Rotation selected by bounded rejection sampling on `t` blocks of `q` fair bits. -/
def rotation (z : Input) : Rotation :=
  sampleRotation (maxRank z.q) (budgetK z.q z.r z.m) z.q z.t
    (min_le_left _ _) (q3Period_le z.q z.r z.m) z.coins

/-- The Q3 multi-round simulator, instantiated from the exact same shared
`breakpointProtocol` as Q2, issuing `NP^O` threshold queries `encodeQuery`. -/
def protocol : Protocol Input SearchState :=
  breakpointProtocol
    (fun z => z.r)
    (fun z => z.m)
    rotation
    (fun z k => encodeQuery z.w (binaryTranscript z.q k))
    (fun _ => false)

/-- Input to the base-oracle verifier for `thresholdLanguage O`: a query
`encodeQuery w cut` together with its hidden-witness certificate `(x, z)`. -/
structure VerifierInput where
  q : Nat
  w : Nat
  cut : Transcript q
  x : Transcript q
  z : Transcript (q * w)

/-- Framed encoding of a `thresholdLanguage` verifier input. -/
def encodeVerifierInput (v : VerifierInput) : List Bool :=
  SATQueryCertificate.frame (encodeQuery v.w v.cut) (List.ofFn v.x ++ List.ofFn v.z)

/-- One-round base-oracle verifier protocol checking `WitnessBreakpoint.accepts`
on the `q` hidden-witness addresses `WitnessBreakpoint.request v.x v.z i`. -/
def verifierProtocol : Protocol VerifierInput (List Bool) where
  rounds _ := 1
  init _ := []
  batch v _ := List.ofFn fun i : Fin v.q => request v.x v.z i
  step _ _ replies := replies
  finish v replies :=
    decide (binaryValue v.cut ≤ binaryValue v.x ∧
      ∀ i : Fin v.q, v.x i = true → replies.getD i.val false = true)

end NPOracle.Q3Simulator
