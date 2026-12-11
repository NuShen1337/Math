import Theoretical.Reverse.ReverseGameUtilModel
import Theoretical.Reverse.BlockConflictModel
import Theoretical.Rank.GlobalRankEncodingModel
import Theoretical.Rank.ActualRankEncodingModel

namespace NPOracle.ReverseGame

open ThresholdEncoding ActualRankEncoding SATQueryCertificate

/-! ### R1: Succinct graphs, dummy-vertex totalization, and flip-block conflict graphs -/

/-- Split a `2 * b`-bit transcript into its left and right `b`-bit halves. -/
def splitPair {b : Nat} (xy : Transcript (2 * b)) : Transcript b × Transcript b :=
  (fun i => xy ⟨i.val, by omega⟩, fun i => xy ⟨b + i.val, by omega⟩)

/-- Join two `b`-bit transcripts into a `2 * b`-bit transcript. -/
def joinPair {b : Nat} (u v : Transcript b) : Transcript (2 * b) :=
  fun i => if h : i.val < b then u ⟨i.val, h⟩ else v ⟨i.val - b, by omega⟩

/-- A finite undirected graph specified succinctly by a validity circuit on `addrBits`-bit
vertex addresses and an adjacency circuit on pairs of addresses (symmetrized by OR). -/
structure SuccinctGraph where
  addrBits : Nat
  valid : BooleanCircuit addrBits
  edge : BooleanCircuit (2 * addrBits)

namespace SuccinctGraph

def isValid (G : SuccinctGraph) (u : Transcript G.addrBits) : Bool :=
  G.valid.eval u

def adj (G : SuccinctGraph) (u v : Transcript G.addrBits) : Bool :=
  G.edge.eval (joinPair u v) || G.edge.eval (joinPair v u)

def IsIndepSet (G : SuccinctGraph) (S : Finset (Transcript G.addrBits)) : Prop :=
  (∀ u ∈ S, G.isValid u = true) ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = false

def IsAlpha (G : SuccinctGraph) (α : Nat) : Prop :=
  (∃ S, G.IsIndepSet S ∧ S.card = α) ∧ ∀ S, G.IsIndepSet S → S.card ≤ α

noncomputable def alpha (G : SuccinctGraph) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ α, G.IsAlpha α then Classical.choose h else 0

def size (G : SuccinctGraph) : Nat :=
  circuitSize G.valid + circuitSize G.edge

end SuccinctGraph

/-- Standard total succinct graph in which every `addrBits`-bit address is a valid vertex. -/
structure TotalSuccinctGraph where
  addrBits : Nat
  edge : BooleanCircuit (2 * addrBits)

namespace TotalSuccinctGraph

def adj (G : TotalSuccinctGraph) (u v : Transcript G.addrBits) : Bool :=
  G.edge.eval (joinPair u v) || G.edge.eval (joinPair v u)

def IsIndepSet (G : TotalSuccinctGraph) (S : Finset (Transcript G.addrBits)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = false

def IsAlpha (G : TotalSuccinctGraph) (α : Nat) : Prop :=
  (∃ S, G.IsIndepSet S ∧ S.card = α) ∧ ∀ S, G.IsIndepSet S → S.card ≤ α

noncomputable def alpha (G : TotalSuccinctGraph) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ α, G.IsAlpha α then Classical.choose h else 0

def size (G : TotalSuccinctGraph) : Nat :=
  circuitSize G.edge

def toSuccinct (G : TotalSuccinctGraph) : SuccinctGraph where
  addrBits := G.addrBits
  valid := BooleanCircuit.constant G.addrBits true
  edge := G.edge

end TotalSuccinctGraph

/-! ### Self-delimiting encodings -/

def encodeGraph (G : SuccinctGraph) : List Bool :=
  unary G.addrBits ++ frame (encodeCircuit G.valid) (encodeCircuit G.edge)

def readGraph (bits : List Bool) : Option SuccinctGraph := do
  let (b, rest) ← readUnary bits
  let (vBits, eBits) ← readFrame rest
  let (vCirc, vTail) ← readCircuit b vBits
  let (eCirc, eTail) ← readCircuit (2 * b) eBits
  if vTail.isEmpty ∧ eTail.isEmpty then
    some ⟨b, vCirc, eCirc⟩
  else none

def encodeTotalGraph (G : TotalSuccinctGraph) : List Bool :=
  unary G.addrBits ++ encodeCircuit G.edge

def readTotalGraph (bits : List Bool) : Option TotalSuccinctGraph := do
  let (b, eBits) ← readUnary bits
  let (eCirc, eTail) ← readCircuit (2 * b) eBits
  if eTail.isEmpty then some ⟨b, eCirc⟩ else none

/-! ### Dummy-vertex totalization (`α ↦ α + 1`) -/

/-- Final combining formula of `totalize`, parameterized by wire indices. -/
def totalizeFormula (b tot : Nat) (vx vy exy eyx : Nat)
    (hb : 2 * (b + 1) ≤ tot) (hvx : vx < tot) (hvy : vy < tot) (hexy : exy < tot) (heyx : eyx < tot) :
    UnboundedFormula (Fin tot) :=
  let hx : UnboundedFormula (Fin tot) := .input ⟨0, by omega⟩
  let hy : UnboundedFormula (Fin tot) := .input ⟨b + 1, by omega⟩
  let dummyX := UnboundedFormula.both hx (.all fun i : Fin b => .neg (.input ⟨i.val + 1, by omega⟩))
  let dummyY := UnboundedFormula.both hy (.all fun i : Fin b => .neg (.input ⟨b + 2 + i.val, by omega⟩))
  let goodX := UnboundedFormula.either (.both (.neg hx) (.input ⟨vx, hvx⟩)) dummyX
  let goodY := UnboundedFormula.either (.both (.neg hy) (.input ⟨vy, hvy⟩)) dummyY
  let bothOrig := UnboundedFormula.both (.neg hx) (.neg hy)
  let origAdj := UnboundedFormula.either (.input ⟨exy, hexy⟩) (.input ⟨eyx, heyx⟩)
  UnboundedFormula.select (.both goodX goodY)
    (.select bothOrig origAdj (.literal false))
    (.literal true)

def totalize (G : SuccinctGraph) : TotalSuccinctGraph :=
  let b := G.addrBits
  let n := 2 * (b + 1)
  let B0 := CircuitBody.empty n
  let argVx : Fin b → Fin (n + B0.gateCount) := fun i => ⟨i.val + 1, by simp [B0, n]; omega⟩
  let B1 := B0.embed G.valid argVx
  let vx := B0.embedOut G.valid argVx
  let argVy : Fin b → Fin (n + B1.gateCount) := fun i => ⟨b + 2 + i.val, by simp [B1, B0, n]; omega⟩
  let B2 := B1.embed G.valid argVy
  let vy := B1.embedOut G.valid argVy
  let argExy : Fin (2 * b) → Fin (n + B2.gateCount) := fun i =>
    ⟨if i.val < b then i.val + 1 else b + 2 + (i.val - b), by simp [B2, B1, B0, n]; split <;> omega⟩
  let B3 := B2.embed G.edge argExy
  let exy := B2.embedOut G.edge argExy
  let argEyx : Fin (2 * b) → Fin (n + B3.gateCount) := fun i =>
    ⟨if i.val < b then b + 2 + i.val else i.val - b + 1, by simp [B3, B2, B1, B0, n]; split <;> omega⟩
  let B4 := B3.embed G.edge argEyx
  let eyx := B3.embedOut G.edge argEyx
  let tot := n + B4.gateCount
  let p := totalizeFormula b tot vx.val vy.val exy.val eyx.val
    (by omega)
    (by have := vx.isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
    (by have := vy.isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
    (by have := exy.isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
    eyx.isLt
  let B5 := B4.push p
  ⟨b + 1, B5.finish (B4.lastWire p)⟩

def totalizeBits (bits : List Bool) : List Bool :=
  match readGraph bits with
  | some G => encodeTotalGraph (totalize G)
  | none => []

/-! ### Compatibility and flip-block formulas -/

/-- Formula expressing `LocalLE G.graph i x_{<i} y_{<i}` on two `q`-bit wire vectors `x, y`. -/
def localLEFormula {α : Type} {q : Nat} (G : CertificateVerifier.Signs q) (i : Fin q)
    (x y : Fin q → UnboundedFormula α) : UnboundedFormula α :=
  .all fun j : Fin i.val =>
    let xj := x ⟨j.val, j.isLt.trans i.isLt⟩
    let yj := y ⟨j.val, j.isLt.trans i.isLt⟩
    .both
      (if G.positive i j then formulaImplies xj yj else .literal true)
      (if G.negative i j then formulaImplies yj xj else .literal true)

/-- Formula expressing `Compatible G.graph x y` on two `q`-bit wire vectors `x, y`. -/
def compatFormula {α : Type} {q : Nat} (G : CertificateVerifier.Signs q)
    (x y : Fin q → UnboundedFormula α) : UnboundedFormula α :=
  .all fun i : Fin q =>
    formulaImplies (x i) (formulaImplies (localLEFormula G i x y) (y i))

/-- Formula expressing `BlocksBefore G.graph (u, v) (u', v')`. -/
def blocksBeforeFormula {α : Type} {q : Nat} (G : CertificateVerifier.Signs q)
    (u v u' v' : Fin q → UnboundedFormula α) : UnboundedFormula α :=
  .both (formulaWordLt v u')
    (.both (.both (compatFormula G u u') (compatFormula G u v'))
           (.both (compatFormula G v u') (compatFormula G v v')))

/-- Edge circuit for the flip-block conflict graph on `2 * (2 * q)` bits. -/
def blockEdgeCircuit {q : Nat} (G : CertificateVerifier.Signs q) : BooleanCircuit (2 * (2 * q)) :=
  let u : Fin q → UnboundedFormula (Fin (2 * (2 * q))) := fun i => .input ⟨i.val, by omega⟩
  let v : Fin q → UnboundedFormula (Fin (2 * (2 * q))) := fun i => .input ⟨q + i.val, by omega⟩
  let u' : Fin q → UnboundedFormula (Fin (2 * (2 * q))) := fun i => .input ⟨2 * q + i.val, by omega⟩
  let v' : Fin q → UnboundedFormula (Fin (2 * (2 * q))) := fun i => .input ⟨3 * q + i.val, by omega⟩
  BooleanCircuit.ofFormula (.neg (.either (blocksBeforeFormula G u v u' v') (blocksBeforeFormula G u' v' u v)))

/-- Shared validity formula for a flip block `(u, v)` given output wires `h, gu, gv`. -/
def globalBlockValidFormula {q tot : Nat} (G : CertificateVerifier.Signs q)
    (h gu gv : Fin tot) (hq : 2 * q ≤ tot) : UnboundedFormula (Fin tot) :=
  let u : Fin q → UnboundedFormula (Fin tot) := fun i => .input ⟨i.val, by omega⟩
  let v : Fin q → UnboundedFormula (Fin tot) := fun i => .input ⟨q + i.val, by omega⟩
  .both (formulaWordLt u v)
    (.both (compatFormula G u v)
      (.both (.xor (.input gu) (.input h)) (.agree (.input gv) (.input h))))

/-- Compile a `GlobalRankEncoding.Instance` to its flip-block conflict graph `C(G, g)`. -/
def compileGlobalBlockGraph (I : GlobalRankEncoding.Instance) : SuccinctGraph :=
  let q := I.queries
  let B0 := CircuitBody.empty (2 * q)
  let B1 := B0.push (.literal false)
  let z0 := B0.lastWire (.literal false)
  let B2 := B1.embed I.outputCircuit (fun _ => z0)
  let hw := B1.embedOut I.outputCircuit (fun _ => z0)
  let B3 := B2.embed I.outputCircuit (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)
  let gu := B2.embedOut I.outputCircuit (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)
  let B4 := B3.embed I.outputCircuit (fun i => ⟨q + i.val, by simp [B3, B2, B1, B0]; omega⟩)
  let gv := B3.embedOut I.outputCircuit (fun i => ⟨q + i.val, by simp [B3, B2, B1, B0]; omega⟩)
  let tot := 2 * q + B4.gateCount
  have h24 : 2 * q + B2.gateCount ≤ tot := by
    dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty]; omega
  have h34 : 2 * q + B3.gateCount ≤ tot := by
    dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty]; omega
  let p := globalBlockValidFormula I.signs (hw.castLE h24) (gu.castLE h34) gv (by omega)
  let B5 := B4.push p
  ⟨2 * q, B5.finish (B4.lastWire p), blockEdgeCircuit I.signs⟩

/-- Compile an `ActualRankEncoding.Instance` to its flip-block conflict graph `C_F`. -/
def compileActualBlockGraph (I : ActualRankEncoding.Instance) : SuccinctGraph :=
  let q := I.queries
  let B0 := CircuitBody.empty (2 * q)
  let B1 := B0.push (.literal false)
  let z0 := B0.lastWire (.literal false)
  let B2 := B1.embed I.outputCircuit (fun _ => z0)
  let hw := B1.embedOut I.outputCircuit (fun _ => z0)
  let B3 := B2.embed I.outputCircuit (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)
  let gu := B2.embedOut I.outputCircuit (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)
  let B4 := B3.embed I.outputCircuit (fun i => ⟨q + i.val, by simp [B3, B2, B1, B0]; omega⟩)
  let gv := B3.embedOut I.outputCircuit (fun i => ⟨q + i.val, by simp [B3, B2, B1, B0]; omega⟩)
  let argLu : (i : Fin q) → Fin i.val → Fin (2 * q + B4.gateCount) :=
    fun i j => ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩
  let B5 := B4.embedFamily I.localCircuit argLu
  let lu := B4.embedFamilyOut I.localCircuit argLu
  let argLv : (i : Fin q) → Fin i.val → Fin (2 * q + B5.gateCount) :=
    fun i j => ⟨q + j.val, by have := j.isLt; have := i.isLt; omega⟩
  let B6 := B5.embedFamily I.localCircuit argLv
  let lv := B5.embedFamilyOut I.localCircuit argLv
  let tot := 2 * q + B6.gateCount
  have h45 : B4.gateCount ≤ B5.gateCount := by
    change B4.gateCount ≤ (B4.embedFamilyAux _ _).val.gateCount
    rw [(B4.embedFamilyAux _ _).property]; omega
  have h56 : B5.gateCount ≤ B6.gateCount := by
    change B5.gateCount ≤ (B5.embedFamilyAux _ _).val.gateCount
    rw [(B5.embedFamilyAux _ _).property]; omega
  have h26 : 2 * q + B2.gateCount ≤ tot := by
    have : B2.gateCount ≤ B4.gateCount := by dsimp [B4, B3, B2, CircuitBody.embed]; omega
    omega
  have h36 : 2 * q + B3.gateCount ≤ tot := by
    have : B3.gateCount ≤ B4.gateCount := by dsimp [B4, B3, CircuitBody.embed]; omega
    omega
  have h46 : 2 * q + B4.gateCount ≤ tot := by omega
  let baseP := globalBlockValidFormula I.signs (hw.castLE h26) (gu.castLE h36) (gv.castLE h46) (by omega)
  let certP : UnboundedFormula (Fin tot) := .all fun i : Fin q =>
    .both
      (formulaImplies (.input ⟨i.val, by omega⟩)
        (.input ⟨(lu i).val, by have hlu : (lu i).val < 2 * q + B5.gateCount := (lu i).isLt; omega⟩))
      (formulaImplies (.input ⟨q + i.val, by omega⟩) (.input (lv i)))
  let p := UnboundedFormula.both baseP certP
  let B7 := B6.push p
  ⟨2 * q, B7.finish (B6.lastWire p), blockEdgeCircuit I.signs⟩

def compileGlobalBlockGraphBits (bits : List Bool) : List Bool :=
  match GlobalRankEncoding.readInstance bits with
  | some I => encodeGraph (compileGlobalBlockGraph I)
  | none => []

def compileActualBlockGraphBits (bits : List Bool) : List Bool :=
  match ActualRankEncoding.readInstance bits with
  | some I => encodeGraph (compileActualBlockGraph I)
  | none => []

/-- Convert a `2 * q`-bit transcript into a `Block q`. -/
def transcriptToBlock {q : Nat} (xy : Transcript (2 * q)) : Block q :=
  fun t => if t then (splitPair xy).2 else (splitPair xy).1

/-- Convert a `Block q` into a `2 * q`-bit transcript. -/
def blockToTranscript {q : Nat} (B : Block q) : Transcript (2 * q) :=
  joinPair (B false) (B true)

end NPOracle.ReverseGame
