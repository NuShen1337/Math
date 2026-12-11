import Theoretical.Hierarchy.H2.H2LownessModel
import Theoretical.Hierarchy.Toda.TodaSharpModel
import Theoretical.Hierarchy.Advice.PrefixZeroErrorModel

namespace NPOracle.H2Closure

open Polynomial BitOracleTime BitQuerySubstitution BitOracleReplay BitEmit
  SATQueryCertificate RawSATBatch TodaExistential.Timed

/-- Zero-error randomized polynomial time with an arbitrary `NP` oracle:
each trial halts within a polynomial clock, outputs `[]` (retry) or `[b]`
(never the wrong bit), and retries on at most `1/3` of all random tapes. -/
def InZPPNP (L : List Bool → Prop) : Prop :=
  ∃ O, InNP O ∧ ∃ (M : Machine) (coins time : Polynomial Nat), ∀ w : List Bool,
    ∃ result : Transcript (coins.eval w.length) → Option Bool,
      (∀ t, Returns M (characteristic O) (beforeInput w t) (result t).toList
        (time.eval w.length)) ∧
      (∀ t, result t = none ∨ result t = some (characteristic L w)) ∧
      3 * eventCount (Transcript (coins.eval w.length)) (fun t => result t = none) ≤
        Fintype.card (Transcript (coins.eval w.length))

/-- Eventual single-batch randomized decision with an arbitrary `NP` oracle:
above `cut`, the query transcript is independent of all oracle replies. -/
def EventuallyBatchNP (L : List Bool → Prop) : Prop :=
  ∃ O, InNP O ∧ ∃ (cut : Nat) (M : Machine) (coins time : Polynomial Nat),
    ∀ w : List Bool, cut ≤ w.length →
      ∃ (qs : Transcript (coins.eval w.length) → List (List Bool))
        (out : (List Bool → Bool) → Transcript (coins.eval w.length) → Bool),
        (∀ A t, TracedReturns M A (beforeInput w t) [out A t] (time.eval w.length) (qs t)) ∧
        3 * eventCount (Transcript (coins.eval w.length))
          (fun t => out (characteristic O) t ≠ characteristic L w) ≤
          Fintype.card (Transcript (coins.eval w.length))

/-- Eventual exact binary computation relative to a fixed oracle `A` (`FBP^A`
on sufficiently long inputs, error at most `1/3`). -/
def EventuallyExactWith (A : List Bool → Prop) (f : List Bool → Nat) : Prop :=
  ∃ (cut : Nat) (M : Machine) (coins time : Polynomial Nat),
    ∀ w : List Bool, cut ≤ w.length →
      ∃ out : Transcript (coins.eval w.length) → List Bool,
        (∀ t, Returns M (characteristic A) (beforeInput w t) (out t) (time.eval w.length)) ∧
        3 * eventCount (Transcript (coins.eval w.length))
          (fun t => BitOracleCount.decode (out t) ≠ f w) ≤
          Fintype.card (Transcript (coins.eval w.length))

/-- Eventual single-batch randomized exact binary computation with an `NP`
oracle (error at most `1/3`). -/
def EventuallyExactNPBatch (f : List Bool → Nat) : Prop :=
  ∃ O, InNP O ∧ ∃ (cut : Nat) (M : Machine) (coins time : Polynomial Nat),
    ∀ w : List Bool, cut ≤ w.length →
      ∃ (qs : Transcript (coins.eval w.length) → List (List Bool))
        (out : (List Bool → Bool) → Transcript (coins.eval w.length) → List Bool),
        (∀ A t, TracedReturns M A (beforeInput w t) (out A t) (time.eval w.length) (qs t)) ∧
        3 * eventCount (Transcript (coins.eval w.length))
          (fun t => BitOracleCount.decode (out (characteristic O) t) ≠ f w) ≤
          Fintype.card (Transcript (coins.eval w.length))

/-- All-lengths single-batch randomized exact binary computation with an `NP`
oracle (error at most `1/3`). -/
def InExactNPBatch (f : List Bool → Nat) : Prop :=
  ∃ O, InNP O ∧ ∃ (M : Machine) (coins time : Polynomial Nat),
    ∀ w : List Bool,
      ∃ (qs : Transcript (coins.eval w.length) → List (List Bool))
        (out : (List Bool → Bool) → Transcript (coins.eval w.length) → List Bool),
        (∀ A t, TracedReturns M A (beforeInput w t) (out A t) (time.eval w.length) (qs t)) ∧
        3 * eventCount (Transcript (coins.eval w.length))
          (fun t => BitOracleCount.decode (out (characteristic O) t) ≠ f w) ≤
          Fintype.card (Transcript (coins.eval w.length))

/-- Full H2 equality chain (`§11.2.4–11.2.5`). -/
def H2Collapse : Prop :=
  InPH = InSigmaTwo ∧
  InSigmaTwo = InPiTwo ∧
  InPiTwo = InZPPNP ∧
  InZPPNP = PrefixSearch.RestartSAT ∧
  PrefixSearch.RestartSAT = InBPPNPBatch ∧
  InBPPNPBatch = InBPPNP

/-- Exact counting H2 equality chain (`§11.3`). -/
def H2ExactCollapse : Prop :=
  InPSharpP = InPH ∧ H2Collapse

/-- Relativized `#P^O`: number of accepting polynomial-length witnesses for a
polynomially clocked adaptive `O`-oracle verifier. -/
def InSharpPRel (O : List Bool → Prop) (f : List Bool → Nat) : Prop :=
  ∃ (M : Machine) (witness time : Polynomial Nat), ∀ w : List Bool,
    (∀ y : Transcript (witness.eval w.length), ∃ b : Bool,
      Returns M (characteristic O) (beforeInput w y) [b] (time.eval w.length)) ∧
    f w = eventCount (Transcript (witness.eval w.length)) (fun y =>
      Returns M (characteristic O) (beforeInput w y) [true] (time.eval w.length))

/-- Relativized `P^{#P^O}`: deterministic polynomial time making adaptive
string-valued count queries to some `f ∈ #P^O`. -/
def InPSharpPRel (O L : List Bool → Prop) : Prop :=
  ∃ f, InSharpPRel O f ∧ ∃ (M : BitValueOracleTime.Machine) (p : Polynomial Nat),
    CountAccess.Decides M f p L

/-- Expected-time zero-error randomized `NP`-oracle trial: `M` computes `L`
without error whenever it halts, and the average halting step count over
`Transcript (coins.eval |w|)` is at most `expected.eval |w|` (so Markov
truncation at `3 * expected` yields retry probability at most `1/3`). -/
def InZPPNPExpectedSteps (L : List Bool → Prop) : Prop :=
  ∃ O, InNP O ∧ ∃ (M : Machine) (coins expected : Polynomial Nat), ∀ w : List Bool,
    ∃ (steps : Transcript (coins.eval w.length) → Nat),
      (∀ t, Returns M (characteristic O) (beforeInput w t) [characteristic L w] (steps t)) ∧
      (∑ t : Transcript (coins.eval w.length), steps t) ≤
        expected.eval w.length * Fintype.card (Transcript (coins.eval w.length))

end NPOracle.H2Closure
