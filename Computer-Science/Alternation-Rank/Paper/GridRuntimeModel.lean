import Paper.GridCostModel
import Paper.ComponentLayoutModel
import Theoretical.Machines.BitOracle.BitWriterIndexModel

open scoped BigOperators

namespace NPOracle.ComponentGrid.Runtime

open Turing

/-- Number of states in the finite `s`-dimensional component grid `∏ i, {0, ..., a i}`. -/
def gridSize (s : Nat) (a : Point (Fin s)) : Nat :=
  ∏ i : Fin s, (a i + 1)

/-- Sum of per-component alternation budgets (an upper bound on every cell value). -/
def totalBudget {s : Nat} (a : Point (Fin s)) : Nat :=
  ∑ i : Fin s, a i

/-- Product of the first `m` radices `(a j + 1)` for `j < m`. -/
def partialSize {s : Nat} (a : Point (Fin s)) (m : Nat) : Nat :=
  ∏ j : Fin s, if j.val < m then a j + 1 else 1

/-- Least-significant-first mixed-radix stride of coordinate `i`. -/
def stride {s : Nat} (a : Point (Fin s)) (i : Fin s) : Nat :=
  partialSize a i.val

/-- Decode a linear index `k` into a grid cell in least-significant-first mixed-radix order. -/
def decodeCell {s : Nat} (a : Point (Fin s)) (k : Nat) : Memo.Cell a :=
  fun i => ⟨(k / stride a i) % (a i + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Encode a grid cell `c` as its linear index `∑ i, c i * stride a i`. -/
def encodeCell {s : Nat} (a : Point (Fin s)) (c : Memo.Cell a) : Nat :=
  ∑ i : Fin s, (c i).val * stride a i

/-- Single dynamic-programming transition at linear index `k`, reading already-filled
predecessors `k - stride a i` from the prefix table `tbl`. -/
def cellValue {s : Nat} (g : Transcript s → Bool) (a : Point (Fin s))
    (tbl : List Nat) (k : Nat) : Nat :=
  let x := decodeCell a k
  let px := parity g (Memo.point x)
  Finset.univ.sup fun i : Fin s =>
    if 0 < (x i).val then
      tbl[k - stride a i]?.getD 0 + bitChange (parity g (Memo.point (Memo.prev x i))) px
    else 0

/-- Sequential mixed-radix DP builder filling the first `m` slots `0, ..., m - 1`
in explicit ascending linear-index order (a topological order on the grid). -/
def buildTable {s : Nat} (g : Transcript s → Bool) (a : Point (Fin s)) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let tbl := buildTable g a k
    tbl ++ [cellValue g a tbl k]

/-- Complete DP table over all `gridSize s a` cells in mixed-radix order. -/
def solveTable {s : Nat} (g : Transcript s → Bool) (a : Point (Fin s)) : List Nat :=
  buildTable g a (gridSize s a)

/-- Final DP entry read from the last slot `gridSize s a - 1`. -/
def solveValue {s : Nat} (g : Transcript s → Bool) (a : Point (Fin s)) : Nat :=
  (solveTable g a)[gridSize s a - 1]?.getD 0

/-- Self-delimiting bit-string encoding of a natural-number DP table: each entry `v`
is stored as a framed unary word of length `2 * v + 1`. -/
def encodeTable (xs : List Nat) : List Bool :=
  xs.flatMap fun v => SATQueryCertificate.frame (List.replicate v true) []

/-- Explicit `2 ^ s`-bit truth table of an `s`-ary outer Boolean function. -/
def encodeTruthTable {s : Nat} (g : Transcript s → Bool) : List Bool :=
  List.ofFn fun k : Fin (2 ^ s) => g (binaryTranscript s k.val)

/-- Self-delimiting encoding of a fixed-`s` grid instance: framed unary bounds
followed by the `2 ^ s`-bit truth table of the outer Boolean function. -/
def encodeFixed {s : Nat} (a : Point (Fin s)) (g : Transcript s → Bool) : List Bool :=
  SATQueryCertificate.frame (encodeTable (List.ofFn a)) (encodeTruthTable g)

/-- Operation counters recorded alongside the sequential mixed-radix DP table.
`writes` counts appended table entries, `decodes` counts linear-index decodings,
`coordChecks` counts coordinate inspections (all `s` coordinates per cell),
`reads` counts predecessor lookups for active coordinates (`0 < x i`), and
`evals` counts calls to the outer Boolean function `g` (one at the current cell
plus one per active predecessor). -/
structure RunState where
  table : List Nat
  writes : Nat
  decodes : Nat
  coordChecks : Nat
  reads : Nat
  evals : Nat

/-- Advance the instrumented sequential DP from cell `k` to cell `k + 1`. -/
def traceStep {s : Nat} (g : Transcript s → Bool) (a : Point (Fin s))
    (k : Nat) (st : RunState) : RunState :=
  let x := decodeCell a k
  let deg := (Memo.inputs x).card
  { table := st.table ++ [cellValue g a st.table k]
    writes := st.writes + 1
    decodes := st.decodes + 1
    coordChecks := st.coordChecks + s
    reads := st.reads + deg
    evals := st.evals + (deg + 1) }

/-- Run `m` sequential mixed-radix DP steps while recording operation counts. -/
def trace {s : Nat} (g : Transcript s → Bool) (a : Point (Fin s)) : Nat → RunState
  | 0 => ⟨[], 0, 0, 0, 0, 0⟩
  | k + 1 => traceStep g a k (trace g a k)

/-- Full instrumented sequential execution over all `gridSize s a` cells. -/
def execute {s : Nat} (g : Transcript s → Bool) (a : Point (Fin s)) : RunState :=
  trace g a (gridSize s a)

/-- A finite component-grid instance specified by component count, per-component
alternation budgets, and an outer Boolean combination function. -/
structure Instance where
  components : Nat
  bound : Point (Fin components)
  output : Transcript components → Bool

/-- Uniform polynomial-time evaluator for the outer Boolean function `g`
relative to an instance encoding `input`. -/
abbrev OutputEvaluator {X : Type} (input : X → List Bool)
    (s : X → Nat) (g : ∀ x, Transcript (s x) → Bool) : Prop :=
  ∀ {Y : Type} {t : Y → List Bool} (u : Y → X)
    (v : ∀ y, Transcript (s (u y))),
    BitEmit.Writes t (fun y => input (u y)) →
    BitEmit.Writes t (fun y => List.ofFn (v y)) →
    BitEmit.Tests t (fun y => g (u y) (v y))

/-- Uniform polynomial-time interface to a family of grid instances without
assuming the product grid size is polynomial in `|input x|` alone. -/
structure UniformRaw {X : Type} (input : X → List Bool) (I : X → Instance) : Prop where
  components : BitEmit.Counts input (fun x => (I x).components)
  bound : BitEmit.Counts (BitEmit.rowInput input (fun x => (I x).components))
    (fun z => (I z.1).bound z.2)
  output : OutputEvaluator input (fun x => (I x).components) (fun x => (I x).output)

/-- Uniform polynomial-time interface to a family of grid instances whose total
grid size `∏ i, (bound i + 1)` is also polynomial-time writable in unary. -/
structure Uniform {X : Type} (input : X → List Bool) (I : X → Instance) : Prop extends
    UniformRaw input I where
  size : BitEmit.Counts input (fun x => gridSize (I x).components (I x).bound)

/-- Frame an encoded instance with `gridSize` unary padding tokens so that a
polynomial-time machine on `paddedInput` runs in time polynomial in
`|input x| + ∏ i, (bound i + 1)` even when the component count grows. -/
def paddedInput {X : Type} (input : X → List Bool) (I : X → Instance) (x : X) : List Bool :=
  SATQueryCertificate.frame (input x)
    (List.replicate (gridSize (I x).components (I x).bound) true)

/-- A single polynomial-time `FinTM2` generator and polynomial clock `P` that
evaluates `f x` in unary within `P.eval (cost x)` steps on every instance `x`
(while halting in `G.clock.eval w.length` steps on all bit strings `w`). -/
def TimedCount {X : Type} (input : X → List Bool) (f cost : X → Nat) : Prop :=
  ∃ (G : SATQueryCertificate.Generator) (P : Polynomial Nat),
    ∀ x, G.generate (input x) = List.replicate (f x) true ∧
      Nonempty (TM2OutputsInTime G.machine
        (cast (congrArg List G.inputBool.symm) (input x))
        (some (cast (congrArg List G.outputBool.symm) (List.replicate (f x) true)))
        (P.eval (cost x)))

end NPOracle.ComponentGrid.Runtime
