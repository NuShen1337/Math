import Theoretical.LocalCert.LocalCertProtocolModel
import Theoretical.LocalCert.OccupancyRenyiModel

open scoped BigOperators

namespace NPOracle.LocalCert

open Occupancy

/-- Pushforward distribution `(τ_* ν)(t) = ∑_{z : τ z = t} ν(z)` on a finite context space. -/
def pushforward {Q Ctx : Type} [Fintype Q] [DecidableEq Ctx]
    (τ : Q → Ctx) (ν : Q → ℝ) (t : Ctx) : ℝ :=
  ∑ z : Q, if τ z = t then ν z else 0

/-- Event mass `ν(E) = ∑ z, ν z * 1_E(z)` on a finite domain. -/
noncomputable def eventMass {Q : Type} [Fintype Q] (ν : Q → ℝ) (E : Q → Prop) : ℝ :=
  mean ν (Occupancy.indicator E)

/-- Finite-space bad-query hit probability `h = Pr_{ω}[∃ i, Z_i ∈ B]` of a randomized
depth-`q` adaptive query tree against stateless `Bernoulli(p)`. -/
noncomputable def treeHitProb {Ω Q Outcome : Type} [Fintype Ω] {q : Nat}
    (p : Q → ℝ) (T : Ω → AdaptiveTree Q Outcome q) (bad : Q → Prop) : ℝ :=
  avgExecExpect p T (fun _ ty => @ite ℝ (∃ i : Fin q, bad (ty.1 i).1) (Classical.propDecidable _) 1 0)

/-- Finite query subspace `{z : List Bool // z.length ≤ maxLen}` used to equip
bounded-length binary words with a canonical `Fintype` instance. -/
abbrev BoundedWord (maxLen : Nat) := {z : List Bool // z.length ≤ maxLen}

/-- Executable enumeration of all bitstrings of length at most `maxLen`. -/
def wordsOfLen : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (wordsOfLen k).flatMap fun w => [false :: w, true :: w]

def wordsLe : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => wordsLe k ++ wordsOfLen (k + 1)

end NPOracle.LocalCert
