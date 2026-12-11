import Theoretical.Games.GameComplexityG4Model

/-! Definitions for G5: projection reductions, genuine `ACC ∘ THR` layered
circuits (arbitrary-weight integer linear threshold bottom layer followed by
`d` layers of `NOT`/`AND`/`OR`/`MOD_m` gates), fixed-topology `MIP(2,1)`
templates, Williams's `NEXP₂ ⊄ qp-ACC ∘ THR` external interface, and binary
`ACC ∘ THR` numerical estimators (§16, G.6). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding _root_.NPOracle.ActualRankEncoding RawSATBatch SATQueryCertificate NondeterministicTime

/-! ### 1. Projection atoms and projection reductions -/

/-- A single output entry of a projection: a constant bit or an input literal. -/
inductive ProjectionAtom (n : Nat) where
  | const (b : Bool)
  | pos (i : Fin n)
  | neg (i : Fin n)
  deriving DecidableEq

def ProjectionAtom.eval {n : Nat} (x : Transcript n) : ProjectionAtom n → Bool
  | .const b => b
  | .pos i => x i
  | .neg i => !x i

/-- A Boolean projection mapping `n` input bits to `m` output bits. -/
abbrev Projection (n m : Nat) := Fin m → ProjectionAtom n

def Projection.eval {n m : Nat} (π : Projection n m) (x : Transcript n) : Transcript m :=
  fun j => (π j).eval x

/-- An asymptotic polynomial-length projection reduction from `(L, ¬L)` to a promise problem `P`. -/
structure ProjectionReduction (L : List Bool → Prop) (P : PromiseProblem) where
  cutoff : Nat
  outLen : Nat → Nat
  polyBound : ∃ p : Polynomial Nat, ∀ n, outLen n ≤ p.eval n
  proj : ∀ n, Projection n (outLen n)
  correct : ∀ (n : Nat) (x : Transcript n), cutoff ≤ n →
    (L (List.ofFn x) → P.yes (List.ofFn ((proj n).eval x))) ∧
    (¬ L (List.ofFn x) → P.no (List.ofFn ((proj n).eval x)))

/-! ### 2. `ACC ∘ THR` layered circuits -/

/-- An integer-weighted linear threshold gate `𝟙[threshold ≤ ∑_i weights_i · x_i]`. -/
structure ThresholdGate (n : Nat) where
  weights : Fin n → Int
  threshold : Int

def ThresholdGate.weightedSum {n : Nat} (g : ThresholdGate n) (x : Transcript n) : Int :=
  ((List.finRange n).map fun i => if x i then g.weights i else 0).sum

def ThresholdGate.eval {n : Nat} (g : ThresholdGate n) (x : Transcript n) : Bool :=
  decide (g.threshold ≤ g.weightedSum x)

/-- Unbounded fan-in `ACC` gate operations with modulus `m`. -/
inductive ACCOp (m : Nat) where
  | not
  | and
  | or
  | mod

/-- A single `ACC[m]` gate of arity `arity` wired to an input layer of width `w`. -/
structure ACCGate (m w : Nat) where
  op : ACCOp m
  arity : Nat
  wire : Fin arity → Fin w

def ACCGate.eval {m w : Nat} (g : ACCGate m w) (v : Transcript w) : Bool :=
  match g.op with
  | .not => !(if h : 0 < g.arity then v (g.wire ⟨0, h⟩) else false)
  | .and => (List.finRange g.arity).all fun j => v (g.wire j)
  | .or => (List.finRange g.arity).any fun j => v (g.wire j)
  | .mod => decide ((total fun j => if v (g.wire j) then 1 else 0) % m ≠ 0)

/-- Stack of `d` layers of `ACC[m]` gates atop `wIn` wires, ending in a single output gate. -/
inductive ACCLayers (m : Nat) : (wIn depth : Nat) → Type where
  | out {wIn : Nat} (wire : Fin wIn) : ACCLayers m wIn 0
  | cons {wIn wMid d : Nat} (gates : Fin wMid → ACCGate m wIn) (rest : ACCLayers m wMid d) :
      ACCLayers m wIn (d + 1)

def ACCLayers.eval {m : Nat} : {wIn d : Nat} → ACCLayers m wIn d → Transcript wIn → Bool
  | _, 0, .out wire, v => v wire
  | _, _ + 1, .cons gates rest, v => rest.eval (fun j => (gates j).eval v)

def ACCLayers.size {m : Nat} : {wIn d : Nat} → ACCLayers m wIn d → Nat
  | _, 0, .out _ => 0
  | _, _ + 1, @ACCLayers.cons _ _ wMid _ _ rest => wMid + rest.size

/-- An `ACC[m] ∘ THR` circuit on `n` inputs of depth `d`: a bottom layer of `thrWidth`
linear threshold gates followed by `d` layers of `ACC[m]` gates. -/
structure LayeredACCCircuit (m n d : Nat) where
  thrWidth : Nat
  thr : Fin thrWidth → ThresholdGate n
  layers : ACCLayers m thrWidth d

def LayeredACCCircuit.eval {m n d : Nat} (C : LayeredACCCircuit m n d) (x : Transcript n) : Bool :=
  C.layers.eval (fun j => (C.thr j).eval x)

def LayeredACCCircuit.size {m n d : Nat} (C : LayeredACCCircuit m n d) : Nat :=
  C.thrWidth + C.layers.size + 1

/-- Quasipolynomial growth `f(n) ≤ 2^{(log₂ n + 2)^c}`. -/
def QuasiPoly (f : Nat → Nat) : Prop :=
  ∃ c : Nat, ∀ n, f n ≤ 2 ^ ((Nat.log2 n + 2) ^ c)

/-- Nonuniform quasipolynomial-size `ACC ∘ THR` decision languages. -/
def InQPACCThr (L : List Bool → Prop) : Prop :=
  ∃ (m d : Nat) (C : ∀ n, LayeredACCCircuit m n d),
    QuasiPoly (fun n => (C n).size) ∧
    ∀ (n : Nat) (x : Transcript n), (C n).eval x = true ↔ L (List.ofFn x)

/-- A promise problem separated by a nonuniform quasipolynomial-size `ACC ∘ THR` family. -/
def SeparatedByQPACCThr (P : PromiseProblem) : Prop :=
  ∃ (m d : Nat) (C : ∀ n, LayeredACCCircuit m n d),
    QuasiPoly (fun n => (C n).size) ∧
    ∀ (n : Nat) (x : Transcript n),
      (P.yes (List.ofFn x) → (C n).eval x = true) ∧
      (P.no (List.ofFn x) → (C n).eval x = false)

/-- External theorem interface (Williams, JACM 2014 & Theory of Computing 2018):
`NEXP₂` does not have nonuniform quasipolynomial-size `ACC ∘ THR` circuits. -/
def WilliamsLowerBound : Prop :=
  ∃ L : List Bool → Prop, NEXP₂ L ∧ ¬ InQPACCThr L

/-- A multi-bit binary numerical estimator in quasipolynomial-size `ACC ∘ THR`
(uniform depth `d` and modulus `m` across all output bits). -/
structure ACCThrEstimator where
  modulus : Nat
  depth : Nat
  width : Nat → Nat
  bit : (s : Nat) → Fin (width s) → LayeredACCCircuit modulus s depth
  polyWidth : ∃ q : Polynomial Nat, ∀ s, width s ≤ q.eval s
  quasiSize : QuasiPoly fun s => (List.finRange (width s)).map (fun j => (bit s j).size) |>.sum

def ACCThrEstimator.value (E : ACCThrEstimator) {s : Nat} (x : Transcript s) : Nat :=
  binaryValue fun j : Fin (E.width s) => (E.bit s j).eval x

/-- `E` approximates global alternation rank `A(G, g)` within factor `p(s)` on valid instances. -/
def ACCThrApproximatesGlobal (p : Polynomial Nat) (E : ACCThrEstimator) : Prop :=
  ∀ (s : Nat) (x : Transcript s) (I : GlobalRankEncoding.Instance) (a : Nat),
    GlobalRankEncoding.readInstance (List.ofFn x) = some I →
    IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) a →
    a ≤ p.eval s * E.value x ∧ E.value x ≤ p.eval s * a

/-- `E` approximates optimal certified rank `μ(F, g)` within factor `p(s)` on valid instances. -/
def ACCThrApproximatesMinRank (p : Polynomial Nat) (E : ACCThrEstimator) : Prop :=
  ∀ (s : Nat) (x : Transcript s) (I : MinRankInstance) (μ : Nat),
    readMinRank (List.ofFn x) = some I →
    IsOptimalCertifiedRank I.system I.outputCircuit.eval μ →
    μ ≤ p.eval s * E.value x ∧ E.value x ≤ p.eval s * μ

/-! ### 3. Fixed-topology circuit and game templates -/

/-- A fixed-topology `UnboundedFormula` template parameterized by `n` input bits,
which enter solely through `.atom` (constant-gate payload) leaves. -/
inductive FormulaTemplate (α : Type) (n : Nat) where
  | atom (a : ProjectionAtom n)
  | input (wire : α)
  | neg (term : FormulaTemplate α n)
  | all {k : Nat} (arguments : Fin k → FormulaTemplate α n)
  | any {k : Nat} (arguments : Fin k → FormulaTemplate α n)

def FormulaTemplate.instantiate {α : Type} {n : Nat} (x : Transcript n) :
    FormulaTemplate α n → UnboundedFormula α
  | .atom a => .literal (a.eval x)
  | .input w => .input w
  | .neg t => .neg (t.instantiate x)
  | .all args => .all fun j => (args j).instantiate x
  | .any args => .any fun j => (args j).instantiate x

structure CircuitTemplate (m n : Nat) where
  gateCount : Nat
  gate : (i : Fin gateCount) → FormulaTemplate (Fin (m + i.val)) n
  output : Fin (m + gateCount)

def CircuitTemplate.instantiate {m n : Nat} (T : CircuitTemplate m n) (x : Transcript n) :
    BooleanCircuit m where
  gateCount := T.gateCount
  gate i := (T.gate i).instantiate x
  output := T.output

/-- A fixed-topology succinct game template at input length `n`. -/
structure GameTemplate (n : Nat) where
  r : Nat
  q₁ : Nat
  q₂ : Nat
  a₁ : Nat
  a₂ : Nat
  question₁ : Fin q₁ → CircuitTemplate r n
  question₂ : Fin q₂ → CircuitTemplate r n
  accept : CircuitTemplate (r + a₁ + a₂) n

def GameTemplate.instantiate {n : Nat} (T : GameTemplate n) (x : Transcript n) : SuccinctGame where
  r := T.r
  q₁ := T.q₁
  q₂ := T.q₂
  a₁ := T.a₁
  a₂ := T.a₂
  question₁ j := (T.question₁ j).instantiate x
  question₂ j := (T.question₂ j).instantiate x
  accept := T.accept.instantiate x

/-- An `MIPProtocol` whose circuits at each input length `n` share a single fixed
topology, with input bits `x` entering solely as `.atom` constant leaves. -/
structure FixedTopologyMIPProtocol (L : List Bool → Prop) extends MIPProtocol L where
  template : ∀ n, GameTemplate n
  polyEncoded : ∃ p : Polynomial Nat, ∀ n,
    (encodeGame ((template n).instantiate (zeroTranscript n))).length ≤ p.eval n
  matchesTemplate : ∀ (n : Nat) (x : Transcript n),
    game (List.ofFn x) = (template n).instantiate x

/-- Fixed-topology form used in the original challenge statements.
`fixedTopology_of_feigeLovasz` derives it from the ordinary protocol theorem. -/
def FixedTopologyFeigeLovaszMIP : Prop :=
  ∀ L : List Bool → Prop, NEXP₂ L → Nonempty (FixedTopologyMIPProtocol L)

end NPOracle.GameComplexity
