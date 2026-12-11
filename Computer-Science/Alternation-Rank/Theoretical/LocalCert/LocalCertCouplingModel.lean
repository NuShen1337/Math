import Paper.DecisionModel
import Theoretical.Witness.ProbabilityModel
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

open scoped BigOperators

namespace NPOracle.LocalCert

/-- Fixed-depth adaptive binary-oracle query tree of exact depth `q`. -/
inductive AdaptiveTree (Query Outcome : Type) : Nat → Type where
  | leaf (out : Outcome) : AdaptiveTree Query Outcome 0
  | query {q : Nat} (z : Query) (next : Bool → AdaptiveTree Query Outcome q) :
      AdaptiveTree Query Outcome (q + 1)

/-- Full execution transcript of a depth-`q` adaptive query tree:
the `q` query-reply pairs followed by the final outcome. -/
abbrev QueryTranscript (Query Outcome : Type) (q : Nat) :=
  (Fin q → Query × Bool) × Outcome

/-- Bernoulli probability mass of bit `b` under success probability `p`. -/
def bern (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- Exact output distribution of `T` against a stateless randomized-response oracle
answering `z` with independent `Bernoulli(p z)` on each call. -/
def execProb {Query Outcome : Type} [DecidableEq Outcome] (p : Query → ℝ) :
    {q : Nat} → AdaptiveTree Query Outcome q → Outcome → ℝ
  | 0, .leaf out, y => if y = out then 1 else 0
  | _ + 1, .query z next, y =>
      p z * execProb p (next true) y + (1 - p z) * execProb p (next false) y

/-- Exact expectation of `f` over the full transcript of `T` against stateless `Bernoulli(p)`. -/
def execExpect {Query Outcome : Type} (p : Query → ℝ) :
    {q : Nat} → AdaptiveTree Query Outcome q → (QueryTranscript Query Outcome q → ℝ) → ℝ
  | 0, .leaf out, f => f (Fin.elim0, out)
  | _ + 1, .query z next, f =>
      p z * execExpect p (next true) (fun ty => f (Fin.cons (z, true) ty.1, ty.2)) +
      (1 - p z) * execExpect p (next false) (fun ty => f (Fin.cons (z, false) ty.1, ty.2))

/-- Exact event probability over the full transcript of `T` against stateless `Bernoulli(p)`. -/
noncomputable def execEventProb {Query Outcome : Type} {q : Nat} (p : Query → ℝ)
    (T : AdaptiveTree Query Outcome q) (E : QueryTranscript Query Outcome q → Prop) : ℝ :=
  execExpect p T (fun ty => @ite ℝ (E ty) (Classical.propDecidable _) 1 0)

/-- Pointwise transcript distribution of `T` against stateless `Bernoulli(p)`. -/
def execTranscriptProb {Query Outcome : Type} [DecidableEq Query] [DecidableEq Outcome]
    (p : Query → ℝ) :
    {q : Nat} → AdaptiveTree Query Outcome q → QueryTranscript Query Outcome q → ℝ
  | 0, .leaf out, (_, y) => if y = out then 1 else 0
  | _ + 1, .query z next, (tr, y) =>
      if (tr 0).1 = z then
        bern (p z) (tr 0).2 * execTranscriptProb p (next (tr 0).2) (Fin.tail tr, y)
      else 0

/-- Expectation of `g` applied to the `i`-th query of `T` under stateless `Bernoulli(p)`. -/
def stepQueryExpect {Query Outcome : Type} {q : Nat} (p : Query → ℝ)
    (T : AdaptiveTree Query Outcome q) (i : Fin q) (g : Query → ℝ) : ℝ :=
  execExpect p T (fun ty => g (ty.1 i).1)

/-- Pointwise marginal distribution of the `i`-th query of `T`. -/
def stepMarginal {Query Outcome : Type} [DecidableEq Query] {q : Nat} (p : Query → ℝ)
    (T : AdaptiveTree Query Outcome q) (i : Fin q) (z : Query) : ℝ :=
  stepQueryExpect p T i (fun w => if w = z then 1 else 0)

/-- Normalized query occupancy distribution `ν̄ = (1 / q) * ∑ i, ν_i`. -/
noncomputable def occupancy {Query Outcome : Type} [DecidableEq Query] {q : Nat}
    (p : Query → ℝ) (T : AdaptiveTree Query Outcome q) (z : Query) : ℝ :=
  (1 / (q : ℝ)) * ∑ i : Fin q, stepMarginal p T i z

/-- Uniformly averaged transcript expectation over a finite random tape `Ω`. -/
noncomputable def avgExecExpect {Ω Query Outcome : Type} [Fintype Ω] {q : Nat}
    (p : Query → ℝ) (T : Ω → AdaptiveTree Query Outcome q)
    (f : Ω → QueryTranscript Query Outcome q → ℝ) : ℝ :=
  (∑ ω : Ω, execExpect p (T ω) (f ω)) / (Fintype.card Ω : ℝ)

/-- Uniformly averaged transcript probability over a finite random tape `Ω`. -/
noncomputable def avgTranscriptProb {Ω Query Outcome : Type} [Fintype Ω]
    [DecidableEq Query] [DecidableEq Outcome] {q : Nat}
    (p : Query → ℝ) (T : Ω → AdaptiveTree Query Outcome q)
    (ty : QueryTranscript Query Outcome q) : ℝ :=
  (∑ ω : Ω, execTranscriptProb p (T ω) ty) / (Fintype.card Ω : ℝ)

/-- Uniformly averaged step-`i` query expectation over `Ω`. -/
noncomputable def avgStepQueryExpect {Ω Query Outcome : Type} [Fintype Ω] {q : Nat}
    (p : Query → ℝ) (T : Ω → AdaptiveTree Query Outcome q) (i : Fin q) (g : Query → ℝ) : ℝ :=
  (∑ ω : Ω, stepQueryExpect p (T ω) i g) / (Fintype.card Ω : ℝ)

/-- Uniformly averaged step-`i` query marginal over `Ω`. -/
noncomputable def avgStepMarginal {Ω Query Outcome : Type} [Fintype Ω] [DecidableEq Query]
    {q : Nat} (p : Query → ℝ) (T : Ω → AdaptiveTree Query Outcome q) (i : Fin q) (z : Query) : ℝ :=
  (∑ ω : Ω, stepMarginal p (T ω) i z) / (Fintype.card Ω : ℝ)

/-- Uniformly averaged occupancy distribution over `Ω`. -/
noncomputable def avgOccupancy {Ω Query Outcome : Type} [Fintype Ω] [DecidableEq Query]
    {q : Nat} (p : Query → ℝ) (T : Ω → AdaptiveTree Query Outcome q) (z : Query) : ℝ :=
  (1 / (q : ℝ)) * ∑ i : Fin q, avgStepMarginal p T i z

/-- Total variation distance on a finite domain. -/
noncomputable def tv {α : Type} [Fintype α] (μ ν : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |μ x - ν x|

/-- Bernoulli total variation distance on `Bool`. -/
def bernDist (p : ℝ) : Bool → ℝ := bern p

/-- Expectation over a variable-depth `OracleDecision` tree against stateless `Bernoulli(p)`. -/
def decisionExpect {Query Outcome : Type} (p : Query → ℝ) :
    OracleDecision Query Outcome → (List (Query × Bool) × Outcome → ℝ) → ℝ
  | .result y, f => f ([], y)
  | .ask z next, f =>
      p z * decisionExpect p (next true) (fun ty => f ((z, true) :: ty.1, ty.2)) +
      (1 - p z) * decisionExpect p (next false) (fun ty => f ((z, false) :: ty.1, ty.2))

/-- Probability that a variable-depth execution hits a query in `bad`. -/
noncomputable def decisionHitProb {Query Outcome : Type} (p : Query → ℝ)
    (bad : Query → Prop) (d : OracleDecision Query Outcome) : ℝ :=
  decisionExpect p d (fun ty =>
    @ite ℝ (∃ zb ∈ ty.1, bad zb.1) (Classical.propDecidable _) 1 0)

/-- Expected sum `E[∑_{i ≤ |trace|} g(Z_i)]` for a variable-depth `OracleDecision` tree. -/
def countingExpect {Query Outcome : Type} (p : Query → ℝ) :
    OracleDecision Query Outcome → (Query → ℝ) → ℝ
  | .result _, _ => 0
  | .ask z next, g =>
      g z + p z * countingExpect p (next true) g + (1 - p z) * countingExpect p (next false) g

/-- Counting measure `Λ(z) = E[∑_{i ≤ |trace|} 1[Z_i = z]]`. -/
def countingMeasure {Query Outcome : Type} [DecidableEq Query] (p : Query → ℝ)
    (d : OracleDecision Query Outcome) (z : Query) : ℝ :=
  countingExpect p d (fun w => if w = z then 1 else 0)

/-- Total expected number of queries made by a variable-depth `OracleDecision` tree. -/
def totalExpectedQueries {Query Outcome : Type} (p : Query → ℝ)
    (d : OracleDecision Query Outcome) : ℝ :=
  countingExpect p d (fun _ => 1)

/-- Maximum root-to-leaf query depth of an `OracleDecision` tree. -/
def decisionDepth {Query Outcome : Type} : OracleDecision Query Outcome → Nat
  | .result _ => 0
  | .ask _ next => 1 + max (decisionDepth (next true)) (decisionDepth (next false))

/-- Pad a variable-depth `OracleDecision` tree to fixed depth `q` using `none` no-op steps. -/
def padTree {Query Outcome : Type} (default : Outcome) :
    (q : Nat) → OracleDecision Query Outcome → AdaptiveTree (Option Query) Outcome q
  | 0, .result y => .leaf y
  | 0, .ask _ _ => .leaf default
  | q + 1, .result y => .query none (fun _ => padTree default q (.result y))
  | q + 1, .ask z next => .query (some z) (fun b => padTree default q (next b))

/-- Extend a response probability `p : Query → ℝ` to `Option Query` with `pOpt p none = 0`. -/
def pOpt {Query : Type} (p : Query → ℝ) : Option Query → ℝ
  | none => 0
  | some z => p z

/-- Deterministic evaluation of an `AdaptiveTree` against a step-indexed reply oracle. -/
def evalTreeDet {Query Outcome : Type} :
    {q : Nat} → (Fin q → Query → Bool) → AdaptiveTree Query Outcome q →
      QueryTranscript Query Outcome q
  | 0, _, .leaf out => (Fin.elim0, out)
  | _ + 1, ans, .query z next =>
      let b := ans 0 z
      let rest := evalTreeDet (fun i => ans i.succ) (next b)
      (Fin.cons (z, b) rest.1, rest.2)

/-- Discrete threshold grid point `T(k) = k / 2^m ∈ {0, Δ, 2Δ, ..., 1 - Δ}`. -/
noncomputable def thresh (m : Nat) (k : Fin (2 ^ m)) : ℝ :=
  (k.val : ℝ) / (2 : ℝ) ^ m

/-- Discrete threshold oracle bit `A_m(z; k) = 1[T(k) < p(z)]`. -/
noncomputable def discAnswer {Query : Type} (m : Nat) (p : Query → ℝ) (k : Fin (2 ^ m)) (z : Query) : Bool :=
  @decide (thresh m k < p z) (Classical.propDecidable _)

/-- Induced marginal acceptance probability `Pr_k[T(k) < p(z)]` of the discrete threshold oracle. -/
noncomputable def discProb {Query : Type} (m : Nat) (p : Query → ℝ) (z : Query) : ℝ :=
  (eventCount (Fin (2 ^ m)) (fun k => thresh m k < p z) : ℝ) / (2 : ℝ) ^ m

/-- Deterministic transcript under `m`-bit thresholds `ks : Fin q → Fin (2^m)`. -/
noncomputable def evalDisc {Query Outcome : Type} {q : Nat} (m : Nat) (p : Query → ℝ)
    (ks : Fin q → Fin (2 ^ m)) (T : AdaptiveTree Query Outcome q) :
    QueryTranscript Query Outcome q :=
  evalTreeDet (fun i => discAnswer m p (ks i)) T

/-- Deterministic transcript obtained by feeding fixed reply bits `claim : Fin q → Bool`. -/
def replayTree {Query Outcome : Type} {q : Nat} (claim : Fin q → Bool)
    (T : AdaptiveTree Query Outcome q) : QueryTranscript Query Outcome q :=
  evalTreeDet (fun i _ => claim i) T

/-- Exact integer ceiling `⌈(if b then kT / 2^m else 1 - kT / 2^m) * U⌉₊` computed by
integer arithmetic on `kT < 2^m`. -/
def reqLower (m kT U : Nat) (b : Bool) : Nat :=
  let num := if b then kT else 2 ^ m - kT
  (num * U + (2 ^ m - 1)) / 2 ^ m

/-- Valid response-probability predicate `∀ z, 0 ≤ p z ∧ p z ≤ 1`. -/
def ValidProb {Query : Type} (p : Query → ℝ) : Prop :=
  ∀ z, 0 ≤ p z ∧ p z ≤ 1

/-- Supremum (as a finite `Finset.sup'` via classical witness on `Fin q → Bool × Nat` or
directly bounded via a function) is avoided by phrasing the 4-message protocol error in
terms of the best Merlin response over `claim : Fin q → Bool` and `U : Fin q → Nat`. -/
def IsFuzzyAt {Query : Type} (m : Nat) (p : Query → ℝ) (ε : ℝ) (z : Query) (k : Fin (2 ^ m)) : Prop :=
  |p z - thresh m k| ≤ 3 * ε

end NPOracle.LocalCert
