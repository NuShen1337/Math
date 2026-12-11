import Theoretical.Reverse.ReverseGameR1Model
import Theoretical.Games.GameDAGModel

namespace NPOracle.ReverseGame

open ThresholdEncoding ActualRankEncoding SATQueryCertificate

/-! ### R2: Succinct two-prover games, conflict game compiler, and strategy repair -/

/-- Self-delimiting sequence of framed bit strings (matches `BitEmit.table`). -/
def frameTable (xs : List (List Bool)) : List Bool :=
  xs.flatMap fun w => frame w []

/-- Concatenate three transcripts of lengths `r`, `a₁`, `a₂`. -/
def join3 {r a₁ a₂ : Nat} (t : Transcript r) (x : Transcript a₁) (y : Transcript a₂) :
    Transcript (r + a₁ + a₂) :=
  fun i =>
    if h1 : i.val < r then t ⟨i.val, h1⟩
    else if h2 : i.val < r + a₁ then x ⟨i.val - r, by omega⟩
    else y ⟨i.val - (r + a₁), by omega⟩

/-- A classical two-prover one-round game specified succinctly by Boolean circuits. -/
structure SuccinctTwoProverGame where
  r : Nat
  q₁ : Nat
  q₂ : Nat
  a₁ : Nat
  a₂ : Nat
  question₁ : Fin q₁ → BooleanCircuit r
  question₂ : Fin q₂ → BooleanCircuit r
  accept : BooleanCircuit (r + a₁ + a₂)

namespace SuccinctTwoProverGame

def toGame (Γ : SuccinctTwoProverGame) : GameDAG.Game Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂ where
  question₁ t i := (Γ.question₁ i).eval (binaryTranscript Γ.r t.val)
  question₂ t j := (Γ.question₂ j).eval (binaryTranscript Γ.r t.val)
  accept t x y := Γ.accept.eval (join3 (binaryTranscript Γ.r t.val) x y)

def OptimalCount (Γ : SuccinctTwoProverGame) (v : Nat) : Prop :=
  Γ.toGame.OptimalCount v

noncomputable def optCount (Γ : SuccinctTwoProverGame) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ v, Γ.OptimalCount v then Classical.choose h else 0

def totalGates (Γ : SuccinctTwoProverGame) : Nat :=
  ((List.finRange Γ.q₁).map fun i => (Γ.question₁ i).gateCount).sum +
  ((List.finRange Γ.q₂).map fun j => (Γ.question₂ j).gateCount).sum +
  Γ.accept.gateCount

def totalFormulaNodes (Γ : SuccinctTwoProverGame) : Nat :=
  ((List.finRange Γ.q₁).map fun i => (Γ.question₁ i).formulaNodes).sum +
  ((List.finRange Γ.q₂).map fun j => (Γ.question₂ j).formulaNodes).sum +
  Γ.accept.formulaNodes

def size (Γ : SuccinctTwoProverGame) : Nat :=
  Γ.totalGates + Γ.totalFormulaNodes

end SuccinctTwoProverGame

def encodeGame (Γ : SuccinctTwoProverGame) : List Bool :=
  unary Γ.r ++ unary Γ.q₁ ++ unary Γ.q₂ ++ unary Γ.a₁ ++ unary Γ.a₂ ++
    frameTable (List.ofFn fun i => encodeCircuit (Γ.question₁ i)) ++
    frameTable (List.ofFn fun j => encodeCircuit (Γ.question₂ j)) ++
    encodeCircuit Γ.accept

def decodeExactCircuit (n : Nat) (bits : List Bool) : Option (BooleanCircuit n) := do
  let (C, tail) ← readCircuit n bits
  if tail.isEmpty then some C else none

def decodeCircuitList (n : Nat) : List (List Bool) → Option (List (BooleanCircuit n))
  | [] => some []
  | b :: bs => do
    let C ← decodeExactCircuit n b
    let Cs ← decodeCircuitList n bs
    some (C :: Cs)

def readGame (bits : List Bool) : Option SuccinctTwoProverGame := do
  let (r, b1) ← readUnary bits
  let (q₁, b2) ← readUnary b1
  let (q₂, b3) ← readUnary b2
  let (a₁, b4) ← readUnary b3
  let (a₂, b5) ← readUnary b4
  let (q1Raw, b6) ← readFrameList q₁ b5
  let (q2Raw, b7) ← readFrameList q₂ b6
  let q1List ← decodeCircuitList r q1Raw
  let q2List ← decodeCircuitList r q2Raw
  let acc ← decodeExactCircuit (r + a₁ + a₂) b7
  if h1 : q1List.length = q₁ then
    if h2 : q2List.length = q₂ then
      some ⟨r, q₁, q₂, a₁, a₂,
        fun i => q1List[i.val]'(by omega),
        fun j => q2List[j.val]'(by omega), acc⟩
    else none
  else none

/-! ### Same-slot reward / off-diagonal conflict game compiler -/

def conflictAcceptFormula (s b tot : Nat) (vu vv euv evu : Nat)
    (hdim : 2 * s + (1 + b) + (1 + b) ≤ tot)
    (hvu : vu < tot) (hvv : vv < tot) (heuv : euv < tot) (hevu : evu < tot) :
    UnboundedFormula (Fin tot) :=
  let si : Fin s → UnboundedFormula (Fin tot) := fun k => .input ⟨k.val, by omega⟩
  let sj : Fin s → UnboundedFormula (Fin tot) := fun k => .input ⟨s + k.val, by omega⟩
  let act₁ : UnboundedFormula (Fin tot) := .input ⟨2 * s, by omega⟩
  let u : Fin b → UnboundedFormula (Fin tot) := fun k => .input ⟨2 * s + 1 + k.val, by omega⟩
  let act₂ : UnboundedFormula (Fin tot) := .input ⟨2 * s + 1 + b, by omega⟩
  let v : Fin b → UnboundedFormula (Fin tot) := fun k => .input ⟨2 * s + 2 + b + k.val, by omega⟩
  let sameSlot := formulaWordEq si sj
  let bothAct := UnboundedFormula.both act₁ act₂
  let bothValid := UnboundedFormula.both (.input ⟨vu, hvu⟩) (.input ⟨vv, hvv⟩)
  let sameVert := formulaWordEq u v
  let adjVert := UnboundedFormula.either (.input ⟨euv, heuv⟩) (.input ⟨evu, hevu⟩)
  let diagOk := UnboundedFormula.both bothAct (UnboundedFormula.both bothValid sameVert)
  let offOk := UnboundedFormula.select bothAct
    (UnboundedFormula.both bothValid (UnboundedFormula.both (.neg sameVert) (.neg adjVert)))
    (.literal true)
  UnboundedFormula.select sameSlot diagOk offOk

def compileConflictGame (G : SuccinctGraph) (s : Nat) : SuccinctTwoProverGame :=
  let b := G.addrBits
  let n := 2 * s + (1 + b) + (1 + b)
  let B0 := CircuitBody.empty n
  let argU : Fin b → Fin (n + B0.gateCount) := fun k => ⟨2 * s + 1 + k.val, by simp [B0, n]; omega⟩
  let B1 := B0.embed G.valid argU
  let vu := B0.embedOut G.valid argU
  let argV : Fin b → Fin (n + B1.gateCount) := fun k => ⟨2 * s + 2 + b + k.val, by simp [B1, B0, n]; omega⟩
  let B2 := B1.embed G.valid argV
  let vv := B1.embedOut G.valid argV
  let argUV : Fin (2 * b) → Fin (n + B2.gateCount) := fun k =>
    ⟨if k.val < b then 2 * s + 1 + k.val else 2 * s + 2 + b + (k.val - b),
      by simp [B2, B1, B0, n]; split <;> omega⟩
  let B3 := B2.embed G.edge argUV
  let euv := B2.embedOut G.edge argUV
  let argVU : Fin (2 * b) → Fin (n + B3.gateCount) := fun k =>
    ⟨if k.val < b then 2 * s + 2 + b + k.val else 2 * s + 1 + (k.val - b),
      by simp [B3, B2, B1, B0, n]; split <;> omega⟩
  let B4 := B3.embed G.edge argVU
  let evu := B3.embedOut G.edge argVU
  let tot := n + B4.gateCount
  let p := conflictAcceptFormula s b tot vu.val vv.val euv.val evu.val
    (by omega)
    (by have := vu.isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
    (by have := vv.isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
    (by have := euv.isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
    evu.isLt
  let B5 := B4.push p
  { r := 2 * s
    q₁ := s
    q₂ := s
    a₁ := 1 + b
    a₂ := 1 + b
    question₁ := fun i => BooleanCircuit.projection ⟨i.val, by omega⟩
    question₂ := fun j => BooleanCircuit.projection ⟨s + j.val, by omega⟩
    accept := B5.finish (B4.lastWire p) }

/-- Encode input `(G, s)` as `unary s ++ encodeGraph G`. -/
def compileConflictGameBits (bits : List Bool) : List Bool :=
  match readUnary bits with
  | some (s, rest) =>
    match readGraph rest with
    | some G => encodeGame (compileConflictGame G s)
    | none => []
  | none => []

/-! ### Deterministic strategy-repair algorithm & operation counts -/

/-- Explicit strategy table assigning each of `N` slots either inactive (`none`) or a vertex. -/
abbrev SuccinctStrategy (N b : Nat) := Fin N → Option (Transcript b)

def transcriptEq {b : Nat} (u v : Transcript b) : Bool :=
  (List.finRange b).all fun i => u i == v i

def validAgree (G : SuccinctGraph) (a b : Option (Transcript G.addrBits)) : Option (Transcript G.addrBits) :=
  match a, b with
  | some u, some v => if transcriptEq u v && G.isValid u then some u else none
  | _, _ => none

def validConflict (G : SuccinctGraph) (a b : Option (Transcript G.addrBits)) : Bool :=
  match a, b with
  | some u, some v => !(G.isValid u && G.isValid v) || transcriptEq u v || G.adj u v
  | _, _ => false

def succinctGameAccepts (G : SuccinctGraph) {N : Nat}
    (p q : SuccinctStrategy N G.addrBits) (i j : Fin N) : Bool :=
  if i = j then (validAgree G (p i) (q i)).isSome else !validConflict G (p i) (q j)

def succinctDiagCount (G : SuccinctGraph) {N : Nat}
    (p q : SuccinctStrategy N G.addrBits) : Nat :=
  total fun i => if (validAgree G (p i) (q i)).isSome then 1 else 0

def succinctOffDiagRejects (G : SuccinctGraph) {N : Nat}
    (p q : SuccinctStrategy N G.addrBits) : Nat :=
  total fun i => total fun j => if i ≠ j ∧ validConflict G (p i) (q j) = true then 1 else 0

def succinctAcceptCount (G : SuccinctGraph) {N : Nat}
    (p q : SuccinctStrategy N G.addrBits) : Nat :=
  total fun i => total fun j => if succinctGameAccepts G p q i j then 1 else 0

/-- Phase 1: scan all `N` diagonal slots, caching agreed valid vertices.
Phase 2: keep slot `i` iff it is an agreed valid vertex and has no conflict with any
strictly earlier agreed valid slot `j < i`. -/
def repairKeepSlot (G : SuccinctGraph) {N : Nat}
    (p q : SuccinctStrategy N G.addrBits) (i : Fin N) : Bool :=
  match validAgree G (p i) (q i) with
  | none => false
  | some u =>
    (List.finRange i.val).all fun j =>
      match validAgree G (p ⟨j.val, j.isLt.trans i.isLt⟩) (q ⟨j.val, j.isLt.trans i.isLt⟩) with
      | none => true
      | some w => !transcriptEq u w && !G.adj u w

def repairStrategy (G : SuccinctGraph) {N : Nat}
    (p q : SuccinctStrategy N G.addrBits) : SuccinctStrategy N G.addrBits :=
  fun i => if repairKeepSlot G p q i then validAgree G (p i) (q i) else none

def repairVertices (G : SuccinctGraph) {N : Nat}
    (p q : SuccinctStrategy N G.addrBits) : List (Transcript G.addrBits) :=
  (List.finRange N).filterMap (repairStrategy G p q)

/-- Explicit resource-accounted execution record for `repairVertices`. -/
structure RepairTrace (b : Nat) where
  vertices : List (Transcript b)
  diagChecks : Nat
  adjQueries : Nat
  validEvals : Nat
  edgeEvals : Nat
  gateWork : Nat

/-- Run the two-phase repair with cached diagonal phase and exact operation accounting. -/
def repairRun (G : SuccinctGraph) {N : Nat}
    (p q : SuccinctStrategy N G.addrBits) : RepairTrace G.addrBits :=
  let diag := (List.finRange N).filterMap fun i =>
    match validAgree G (p i) (q i) with
    | some u => some (i, u)
    | none => none
  let rec go (seen : List (Fin N × Transcript G.addrBits))
      (rem : List (Fin N × Transcript G.addrBits)) (acc : List (Transcript G.addrBits))
      (adjQ edgeE work : Nat) : RepairTrace G.addrBits :=
    match rem with
    | [] => ⟨acc.reverse, N, adjQ, 2 * N, edgeE, work⟩
    | (i, u) :: rest =>
      let ok := seen.all fun (_, w) => !transcriptEq u w && !G.adj u w
      let k := seen.length
      let acc' := if ok then u :: acc else acc
      go ((i, u) :: seen) rest acc' (adjQ + k) (edgeE + 2 * k)
        (work + 2 * k * circuitSize G.edge)
  go [] diag [] 0 0 (2 * N * circuitSize G.valid)

/-! ### Encoding for the polynomial-time strategy-repair TM -/

def encodeOptionVertex {b : Nat} : Option (Transcript b) → List Bool
  | none => false :: List.replicate b false
  | some v => true :: List.ofFn v

def encodeStrategy {N b : Nat} (p : SuccinctStrategy N b) : List Bool :=
  (List.finRange N).flatMap fun i => encodeOptionVertex (p i)

def encodeRepairInput (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits) : List Bool :=
  frame (encodeGraph G) (unary N ++ encodeStrategy p ++ encodeStrategy q)

def encodeVertexList {b : Nat} (vs : List (Transcript b)) : List Bool :=
  unary vs.length ++ vs.flatMap List.ofFn

end NPOracle.ReverseGame
