import Theoretical.Games.GameComplexityG1Model
import Theoretical.Rank.NondeterministicTimeModel
import Theoretical.Rank.RankComplexityModel
import Theoretical.Rank.PolynomialWitnessModel
import Theoretical.Hierarchy.Toda.TodaWitnessModel

/-! Definitions for G2: explicit `FeigeLovaszMIP` interface, promise problems,
polynomial-factor global alternation rank gap, `NSUBEXP₂`, approximation
barriers, and short bidirectional NP certificate barriers (§16, G.3). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding SATQueryCertificate NondeterministicTime TodaExistential.Timed

/-- A uniform polynomial-time 2-prover 1-round MIP protocol with completeness 1
and soundness `< 2^{-n}` producing succinct circuits of `SuccinctGame`. -/
structure MIPProtocol (L : List Bool → Prop) where
  game : List Bool → SuccinctGame
  compile : Generator
  compile_eq : ∀ x : List Bool, compile.generate x = encodeGame (game x)
  complete : ∀ x : List Bool, L x → (game x).OptimalCount (2 ^ (game x).r)
  sound : ∀ x : List Bool, ¬ L x → ∀ M : Nat, (game x).OptimalCount M →
    2 ^ x.length * M < 2 ^ (game x).r

/-- External theorem interface (Feige–Lovász, STOC 1992, Def. 1.1 & Thm. 1.2):
every language in `NEXP₂` admits a 2-prover 1-round MIP protocol with perfect
completeness and soundness error `< 2^{-n}`. -/
def FeigeLovaszMIP : Prop :=
  ∀ L : List Bool → Prop, NEXP₂ L → Nonempty (MIPProtocol L)

/-- A promise problem over binary strings. -/
structure PromiseProblem where
  yes : List Bool → Prop
  no : List Bool → Prop
  disjoint : ∀ w : List Bool, ¬ (yes w ∧ no w)

/-- The complementary promise problem swapping YES and NO instances. -/
def PromiseProblem.swap (P : PromiseProblem) : PromiseProblem where
  yes := P.no
  no := P.yes
  disjoint w h := P.disjoint w ⟨h.2, h.1⟩

/-- A deterministic polynomial-time many-one reduction from a decision language
`L` to a promise problem `P`. -/
def PolyManyOnePromiseReduction (L : List Bool → Prop) (P : PromiseProblem) : Prop :=
  ∃ G : Generator, ∀ x : List Bool,
    (L x → P.yes (G.generate x)) ∧ (¬ L x → P.no (G.generate x))

/-- A language `S` separates a promise problem `P`. -/
def SeparatesPromise (S : List Bool → Prop) (P : PromiseProblem) : Prop :=
  (∀ w, P.yes w → S w) ∧ (∀ w, P.no w → ¬ S w)

/-- Global alternation rank gap promise problem: for `factor = max 1 (p.eval s)`
where `s = bits.length`, distinguish valid instances `(G, g, K)` with
`A(G, g) ≥ K` from those with `factor^2 * A(G, g) < K`. -/
def globalRankGap (p : Polynomial Nat) : PromiseProblem where
  yes bits := ∃ I, GlobalRankEncoding.readInstance bits = some I ∧
    RankAtLeast I.signs.graph I.outputCircuit.eval (topSystem I.queries) I.threshold
  no bits := ∃ I, GlobalRankEncoding.readInstance bits = some I ∧
    ∀ a, RankAtLeast I.signs.graph I.outputCircuit.eval (topSystem I.queries) a →
      (max 1 (p.eval bits.length)) ^ 2 * a < I.threshold
  disjoint bits := by
    rintro ⟨⟨I, hI, hy⟩, ⟨J, hJ, hn⟩⟩
    obtain rfl : I = J := Option.some.inj (hI.symm.trans hJ)
    have hlt := hn I.threshold hy
    have hge : 1 ≤ (max 1 (p.eval bits.length)) ^ 2 := one_le_pow₀ (le_max_left 1 _)
    have hmul : I.threshold ≤ (max 1 (p.eval bits.length)) ^ 2 * I.threshold :=
      Nat.le_mul_of_pos_left _ hge
    omega

/-- Exact ceiling `⌈n^(1/k)⌉` for `k ≥ 1`: the number of `m ≤ n` with `m^k < n`. -/
def nthRootCeil (n k : Nat) : Nat :=
  ((List.range (n + 1)).filter fun m => decide (m ^ k < n)).length

/-- Nondeterministic subexponential time `⋂_{k ≥ 1} ⋃_c NTIME₂(2^{⌈n^{1/k}⌉ + c})`. -/
def NSUBEXP₂ (L : List Bool → Prop) : Prop :=
  ∀ k : Nat, 0 < k → ∃ c : Nat, NTIME₂ (fun n => 2 ^ (nthRootCeil n k + c)) L

/-- External theorem interface (nondeterministic time hierarchy): `NEXP₂ ⊄ NSUBEXP₂`. -/
def NExpNotNSubexp : Prop :=
  ∃ L : List Bool → Prop, NEXP₂ L ∧ ¬ NSUBEXP₂ L

/-- A deterministic polynomial-time `p`-factor approximator for global alternation
rank `A(G, g)` on all validly encoded instances (output read as big-endian Nat). -/
def ApproximatesGlobalRank (p : Polynomial Nat) (F : Generator) : Prop :=
  ∀ (bits : List Bool) (I : GlobalRankEncoding.Instance) (a : Nat),
    GlobalRankEncoding.readInstance bits = some I →
    IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) a →
    let est := readNat (F.generate bits)
    let f := p.eval bits.length
    a ≤ f * est ∧ est ≤ f * a

/-- Short deterministic polynomial-time NP certificates separating `P.yes` from `P.no`. -/
def HasShortPromiseCertificates (P : PromiseProblem) : Prop :=
  ∃ (bound : Polynomial Nat) (verify : List Bool → List Bool → Bool),
    PolynomialVerifier verify ∧
    (∀ w, P.yes w → ∃ cert : List Bool, cert.length ≤ bound.eval w.length ∧ verify w cert = true) ∧
    (∀ w, P.no w → ∀ cert : List Bool, cert.length ≤ bound.eval w.length → verify w cert = false)

/-- Constant YES instance `(0, ∅, false, 0)` for `globalRankGap`. -/
def trivialGlobalYes : GlobalRankEncoding.Instance where
  queries := 0
  signs := ⟨fun i => i.elim0, fun i => i.elim0⟩
  outputCircuit := BooleanCircuit.constant 0 false
  threshold := 0

/-- Constant NO instance `(0, ∅, false, 1)` for `globalRankGap`. -/
def trivialGlobalNo : GlobalRankEncoding.Instance where
  queries := 0
  signs := ⟨fun i => i.elim0, fun i => i.elim0⟩
  outputCircuit := BooleanCircuit.constant 0 false
  threshold := 1

end NPOracle.GameComplexity
