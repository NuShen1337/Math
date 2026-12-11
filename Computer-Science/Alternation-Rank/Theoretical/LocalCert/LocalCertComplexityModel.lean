import Theoretical.Hierarchy.H2.H2LownessModel
import Theoretical.Hierarchy.H2.H2ClosureModel
import Theoretical.Hierarchy.Advice.RandomQueryModel

open scoped BigOperators

namespace NPOracle.LocalCert

open Polynomial BitEmit BitOracleTime BitQuerySubstitution
  SATQueryCertificate RawSATBatch TodaExistential.Timed
  H2Lowness H2Closure RandomQuery

/-- Polynomial-time Karp (many-one) `NP`-hardness: every language in `InNP` reduces
to `L` via a single clocked `Generator`. -/
def NPHard (L : List Bool → Prop) : Prop :=
  ∀ K : List Bool → Prop, InNP K → ∃ G : Generator, ∀ w : List Bool, K w ↔ L (G.generate w)

/-- Relativized `BPP^O` (adaptive polynomially clocked randomized oracle decision). -/
abbrev InBPPOracle (O L : List Bool → Prop) : Prop :=
  BitQuerySubstitution.RandomizedWith O L

/-- Uniform polynomial-size non-adaptive randomized self-reduction specification (§B.11.2). -/
structure NonAdaptiveRSRSpec where
  coins : Nat → Nat
  slots : Nat → Nat
  slots_pos : ∀ n, 0 < slots n
  ask : (w : List Bool) → Transcript (coins w.length) → Fin (slots w.length) → List Bool
  post : (w : List Bool) → Transcript (coins w.length) → Transcript (slots w.length) → Bool

namespace NonAdaptiveRSRSpec

variable (R : NonAdaptiveRSRSpec)

abbrev Seed := Σ w : List Bool, Transcript (R.coins w.length)
abbrev Reply := Σ a : R.Seed, Transcript (R.slots a.1.length)

def seedWord (a : R.Seed) : List Bool := frame a.1 (List.ofFn a.2)
def replyWord (a : R.Reply) : List Bool := frame (R.seedWord a.1) (List.ofFn a.2)
def count (a : R.Seed) : Nat := R.slots a.1.length

/-- Uniform polynomial-time computability of the coin count, slot count, queries,
and post-processing predicate. -/
def Clocked : Prop :=
  Counts (id : List Bool → List Bool) (fun w => R.coins w.length) ∧
  Counts (id : List Bool → List Bool) (fun w => R.slots w.length) ∧
  Writes (rowInput R.seedWord R.count) (fun z => R.ask z.1.1 z.1.2 z.2) ∧
  Tests R.replyWord (fun z => R.post z.1.1 z.1.2 z.2)

/-- Correctness (error `≤ 1/3`) and strictly length-dependent per-slot query marginals
for language `L`. -/
def Reduces (L : List Bool → Prop) : Prop :=
  (∀ w : List Bool,
    3 * eventCount (Transcript (R.coins w.length))
      (fun r => R.post w r (fun j => characteristic L (R.ask w r j)) ≠ characteristic L w) ≤
      Fintype.card (Transcript (R.coins w.length))) ∧
  (∀ (w w' : List Bool) (h : w.length = w'.length) (j : Fin (R.slots w.length)) (y : List Bool),
    eventCount (Transcript (R.coins w.length)) (fun r => R.ask w r j = y) =
      eventCount (Transcript (R.coins w'.length)) (fun r => R.ask w' r (h ▸ j) = y))

end NonAdaptiveRSRSpec

/-- `L` admits a uniform polynomial-size non-adaptive randomized self-reduction whose
per-slot query marginals depend only on the input length (§B.11.2, hypothesis 1). -/
def NonAdaptiveRSR (L : List Bool → Prop) : Prop :=
  ∃ R : NonAdaptiveRSRSpec, R.Clocked ∧ R.Reduces L

/-- Collapse chain from Corollary 2 (§B.11.2):
`PH = Σ₂^p = Π₂^p = ZPP^NP = BPP^NP`. -/
def Corollary2Collapse : Prop :=
  InPH = InSigmaTwo ∧
  InSigmaTwo = InPiTwo ∧
  InPiTwo = InZPPNP ∧
  InZPPNP = InBPPNP

end NPOracle.LocalCert
