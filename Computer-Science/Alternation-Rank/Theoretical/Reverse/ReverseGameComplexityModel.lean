import Theoretical.Reverse.ReverseGameR3Model

namespace NPOracle.ReverseGame

open ThresholdEncoding ActualRankEncoding SATQueryCertificate

/-! ### Complexity classes, uniform `MIP(2,1)` interface, and `MinRank` target -/

/-- Functions computable in deterministic polynomial time with adaptive access to an `NEXP₂` oracle. -/
abbrev InFPNEXP₂ : (List Bool → List Bool) → Prop :=
  BitOracleTime.FPWithNEXP₂

/-- Languages decidable in deterministic polynomial time with adaptive access to an `NEXP₂` oracle. -/
def InPNEXP₂ (L : List Bool → Prop) : Prop :=
  InFPNEXP₂ (fun w => [BitOracleTime.characteristic L w])

/-- A uniform polynomial-time family of succinct two-prover one-round games with perfect
completeness and exponentially small soundness (`< 2^{-|w|}`). -/
structure UniformMIP (L : List Bool → Prop) where
  gen : Generator
  decoded : ∀ w : List Bool, ∃ Γ : SuccinctTwoProverGame,
    gen.generate w = encodeGame Γ ∧
    (L w → Γ.OptimalCount (2 ^ Γ.r)) ∧
    (¬ L w → ∀ M, Γ.OptimalCount M → 2 ^ w.length * M < 2 ^ Γ.r)

/-- Explicit hypothesis interface for the Feige–Lovász `MIP(2,1) = NEXP` theorem with
exponentially small soundness (never declared as an `axiom`). -/
def FeigeLovaszMIP₂ : Prop :=
  ∀ L : List Bool → Prop, NondeterministicTime.NEXP₂ L → Nonempty (UniformMIP L)

/-- Optimal certified rank `μ(F; g)` on an `ActualRankEncoding.Instance` (ignoring `I.signs`). -/
noncomputable def exactMinRankVal (I : ActualRankEncoding.Instance) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ k, IsOptimalCertifiedRank I.system I.outputCircuit.eval k then Classical.choose h else 0

/-- Canonical big-endian encoding of `μ(F; g)` (`[]` on malformed inputs). -/
noncomputable def exactMinRank (w : List Bool) : List Bool :=
  match ActualRankEncoding.readInstance w with
  | some I => encodeNat (exactMinRankVal I)
  | none => []

/-- Fixed-width (`I.queries`-bit) big-endian encoding of `μ(F; g)` (`[]` on malformed inputs). -/
noncomputable def exactMinRankBits (w : List Bool) : List Bool :=
  match ActualRankEncoding.readInstance w with
  | some I => List.ofFn (binaryTranscript I.queries (exactMinRankVal I))
  | none => []

/-- Threshold language `{(I) : I.threshold ≤ μ(I.system; I.outputCircuit)}`. -/
def MinRankHigh (w : List Bool) : Prop :=
  ∃ I, ActualRankEncoding.readInstance w = some I ∧
    ∀ G : SignedDAG I.queries, RelativeValid G I.system →
      RankAtLeast G I.outputCircuit.eval (Completion G I.system) I.threshold

/-- Single-call metric completeness for `FP^{NEXP₂}`. -/
abbrev MetricCompleteFPNEXP₂ (target : List Bool → List Bool) : Prop :=
  InFPNEXP₂ target ∧ ∀ f, InFPNEXP₂ f → Krentel.MetricReduction f target

/-- Polynomial-time many-one completeness for `P^{NEXP₂}`. -/
abbrev PNEXP₂Complete (target : List Bool → Prop) : Prop :=
  InPNEXP₂ target ∧ ∀ L, InPNEXP₂ L → NondeterministicTime.PolyReduces L target

end NPOracle.ReverseGame
