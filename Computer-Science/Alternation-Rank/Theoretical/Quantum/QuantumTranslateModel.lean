import Theoretical.Witness.QuantumOracleCircuitModel
import Theoretical.Witness.UniformQuantumCircuitModel
import Theoretical.Witness.RelativeGatesModel
import Theoretical.Quantum.QuantumCompileReplaceModel
import Theoretical.Witness.WitnessScheduleModel
import Theoretical.Witness.LayerTrialModel

open scoped BigOperators

namespace NPOracle.OracleDiagonal.QuantumTranslate

open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile
open QuantumOracleCircuit UniformQuantumCircuit QuantumReplace

section GateLibraryCompilation

/-- A semantics-preserving exact compilation from gate library `lib₁` to gate library `lib₂`,
implementing each gate `g : G₁` with `aux g` reusable clean ancilla wires (restored to `|0⟩`). -/
structure LibraryCompilation {G₁ G₂ : Type} (lib₁ : Library G₁) (lib₂ : Library G₂) where
  aux : G₁ → Nat
  impl : (g : G₁) → List (Call lib₂ (lib₁.arity g + aux g))
  exact : ∀ (g : G₁) (ψ : State (lib₁.arity g)),
    eval (impl g) (padState (Nat.le_add_right _ _) ψ) =
      padState (Nat.le_add_right _ _) (lib₁.action g ψ)

/-- Maximum auxiliary wire count across a gate list under `C`. -/
def maxListAux {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {w : Nat}
    (C : LibraryCompilation lib₁ lib₂) (gs : List (Call lib₁ w)) : Nat :=
  (gs.map fun c => C.aux c.gate).foldr max 0

/-- Maximum auxiliary wire count across a `QuantumOracleCircuit.Program`. -/
def programMaxAux {G₁ G₂ V : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {w : Nat}
    (C : LibraryCompilation lib₁ lib₂) (p : Program lib₁ V w) : Nat :=
  max (maxListAux C p.prepare) ((p.stages.map fun s => maxListAux C s.gates).foldr max 0)

/-- Maximum auxiliary wire count across a `GateQueryProgram`. -/
def gateProgramMaxAux {G₁ G₂ Addr : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {w : Nat}
    (C : LibraryCompilation lib₁ lib₂) (p : GateQueryProgram lib₁ Addr w) : Nat :=
  max (maxListAux C p.prepare) ((p.stages.map fun s => maxListAux C s.gates).foldr max 0)

/-- Routing permutation sending `0 .. arity - 1` to `c.order 0 .. arity - 1` and
`arity .. arity + aux - 1` to fresh clean ancillas `wires .. wires + aux - 1`. -/
def routeCallPerm {G₁ : Type} {lib₁ : Library G₁} {wires aux maxAux : Nat}
    (c : Call lib₁ wires) (haux : aux ≤ maxAux) : Equiv.Perm (Fin (wires + maxAux)) :=
  let k := lib₁.arity c.gate
  let slots : Fin (k + aux) → Fin (wires + maxAux) := fun i =>
    if hi : i.val < k then
      let orig := c.order ⟨i.val, lt_of_lt_of_le hi c.fits⟩
      ⟨orig.val, lt_of_lt_of_le orig.isLt (Nat.le_add_right _ _)⟩
    else
      ⟨wires + (i.val - k), by omega⟩
  placePerm slots

/-- Compile a single `Call lib₁ wires` into `List (Call lib₂ (wires + maxAux))`,
routing its ancillas to `[wires, wires + C.aux c.gate)`. -/
def compileCall {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {wires maxAux : Nat}
    (C : LibraryCompilation lib₁ lib₂) (c : Call lib₁ wires) (haux : C.aux c.gate ≤ maxAux) :
    List (Call lib₂ (wires + maxAux)) :=
  have hfit : lib₁.arity c.gate + C.aux c.gate ≤ wires + maxAux := Nat.add_le_add c.fits haux
  let route := routeCallPerm c haux
  (C.impl c.gate).map fun d =>
    ⟨d.gate, (embedPerm hfit d.order).trans route, d.fits.trans hfit⟩

/-- Compile a gate list over `lib₁` into `lib₂` on `wires + maxAux` wires. -/
def compileGates {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {wires maxAux : Nat}
    (C : LibraryCompilation lib₁ lib₂) (gs : List (Call lib₁ wires))
    (haux : ∀ c ∈ gs, C.aux c.gate ≤ maxAux) : List (Call lib₂ (wires + maxAux)) :=
  gs.attach.flatMap fun ⟨c, hc⟩ => compileCall C c (haux c hc)

/-- Compile a `QuantumOracleCircuit.Program` from `lib₁` to `lib₂` reusing `maxAux` ancillas. -/
def compileProgram {G₁ G₂ V : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {wires : Nat}
    (C : LibraryCompilation lib₁ lib₂) (maxAux : Nat) (p : Program lib₁ V wires)
    (hprep : ∀ c ∈ p.prepare, C.aux c.gate ≤ maxAux)
    (hstages : ∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ maxAux) :
    Program lib₂ V (wires + maxAux) :=
  let hw : wires ≤ wires + maxAux := Nat.le_add_right _ _
  { input := padBits p.input
    prepare := compileGates C p.prepare hprep
    stages := p.stages.attach.map fun ⟨s, hs⟩ =>
      ⟨embedLayout hw s.layout, s.kind, compileGates C s.gates (hstages s hs)⟩
    output := p.output.map fun i => ⟨i.val, lt_of_lt_of_le i.isLt hw⟩ }

/-- Compile a `GateQueryProgram` from `lib₁` to `lib₂` reusing `maxAux` ancillas. -/
def compileGateQueryProgram {G₁ G₂ Addr : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {wires : Nat}
    (C : LibraryCompilation lib₁ lib₂) (maxAux : Nat) (p : GateQueryProgram lib₁ Addr wires)
    (hprep : ∀ c ∈ p.prepare, C.aux c.gate ≤ maxAux)
    (hstages : ∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ maxAux) :
    GateQueryProgram lib₂ Addr (wires + maxAux) :=
  let hw : wires ≤ wires + maxAux := Nat.le_add_right _ _
  { input := padBits p.input
    prepare := compileGates C p.prepare hprep
    stages := p.stages.attach.map fun ⟨s, hs⟩ =>
      ⟨embedLayout hw s.layout, s.decode, compileGates C s.gates (hstages s hs)⟩
    output := p.output.map fun i => ⟨i.val, lt_of_lt_of_le i.isLt hw⟩ }

/-- Uniform computable data accompanying a `LibraryCompilation` for `CircuitCode` translation,
with uniform constants `auxBound` and `lenBound` bounding per-gate ancillas and expansion length. -/
structure UniformLibraryCompilation {G₁ G₂ : Type} [Encodable G₁] [Encodable G₂]
    (lib₁ : Library G₁) (lib₂ : Library G₂) extends LibraryCompilation lib₁ lib₂ where
  arityOf : Nat → Option Nat
  codeMap : Nat → Option (List GateCode)
  auxBound : Nat
  lenBound : Nat
  aux_le : ∀ g, aux g ≤ auxBound
  len_le : ∀ g, (impl g).length ≤ lenBound
  arity_spec : ∀ k g, Encodable.decode k = some g → arityOf k = some (lib₁.arity g)
  codeMap_spec : ∀ k g, Encodable.decode k = some g →
    ∃ raw, codeMap k = some raw ∧ raw.mapM (readGate lib₂ (lib₁.arity g + aux g)) = some (impl g)
  arity_comp : Computable arityOf
  codeMap_comp : Computable codeMap

/-- Uniform `CircuitCode` translator using `arityOf`, `codeMap`, and `auxBound`. -/
def compileCircuitCode (arityOf : Nat → Option Nat) (codeMap : Nat → Option (List GateCode))
    (auxBound : Nat) (raw : CircuitCode) : CircuitCode :=
  let (wires, input, prepare, stages, output) := raw
  let wires' := wires + auxBound
  let expandGate (gc : GateCode) : List GateCode :=
    match arityOf gc.1, codeMap gc.1 with
    | some k, some implCodes =>
      let slots := (List.range k).map (evalWireCode gc.2) ++
        (List.range auxBound).map (wires + ·)
      let routeSwaps := placeListSwapsAux wires' 0 slots
      implCodes.map fun (sym, sw) => (sym, sw ++ routeSwaps)
    | _, _ => []
  (wires', input ++ List.replicate auxBound false,
    prepare.flatMap expandGate,
    stages.map fun (wd, ab, pl, kind, gs) => (wd, ab, pl, kind, gs.flatMap expandGate),
    output)

end GateLibraryCompilation

section VerifierLibraryCompilation

/-- Semantics-preserving translation between two `VerifierLibrary` encodings. -/
structure VerifierCompilation {V₁ C₁ V₂ C₂ : Type}
    (ver₁ : VerifierLibrary V₁ C₁) (ver₂ : VerifierLibrary V₂ C₂) where
  mapCode : V₁ → V₂
  equiv : ∀ (v : V₁) (n : Nat) (w : Word) (O : Oracle), w.length ≤ n →
    (ClockedVerifier.query (ver₁.step v) (ver₁.time v n) (ver₁.space v n) (ver₁.initial v w)).answer O =
      (ClockedVerifier.query (ver₂.step (mapCode v)) (ver₂.time (mapCode v) n)
        (ver₂.space (mapCode v) n) (ver₂.initial (mapCode v) w)).answer O

/-- Translate a `QuantumOracleCircuit.Program` along `VC` with zero wire/gate/round overhead. -/
def compileVerifierProgram {G V₁ C₁ V₂ C₂ : Type} {lib : Library G} {wires : Nat}
    {ver₁ : VerifierLibrary V₁ C₁} {ver₂ : VerifierLibrary V₂ C₂}
    (VC : VerifierCompilation ver₁ ver₂) (p : Program lib V₁ wires) : Program lib V₂ wires where
  input := p.input
  prepare := p.prepare
  stages := p.stages.map fun s =>
    ⟨s.layout, match s.kind with | .direct => .direct | .verifier v => .verifier (VC.mapCode v), s.gates⟩
  output := p.output

/-- Translate a `CircuitCode`'s verifier tags along `f : Nat → Nat`. -/
def mapVerifierCircuitCode (f : Nat → Nat) (raw : CircuitCode) : CircuitCode :=
  let (wires, input, prepare, stages, output) := raw
  (wires, input, prepare, stages.map fun (wd, ab, pl, kind, gs) => (wd, ab, pl, kind.map f, gs), output)

/-- Uniform computable data accompanying a `VerifierCompilation` with polynomial overhead. -/
structure UniformVerifierCompilation {V₁ C₁ V₂ C₂ : Type} [Encodable V₁] [Encodable V₂]
    (ver₁ : VerifierLibrary V₁ C₁) (ver₂ : VerifierLibrary V₂ C₂) extends
    VerifierCompilation ver₁ ver₂ where
  tagMap : Nat → Nat
  tagMap_spec : ∀ k v, Encodable.decode k = some v → Encodable.decode (tagMap k) = some (mapCode v)
  tagMap_comp : Computable tagMap
  overheadDeg : Nat
  overheadConst : Nat
  time_le : ∀ v n, ver₂.time (mapCode v) n ≤ overheadConst * (ver₁.time v n + n + 1) ^ overheadDeg
  space_le : ∀ v n, ver₂.space (mapCode v) n ≤ overheadConst * (ver₁.space v n + n + 1) ^ overheadDeg

end VerifierLibraryCompilation

section CrossModelTranslations

/-- Translate any `QuantumOracleCircuit.Program` into a `GateQueryProgram lib LayerQuery wires`
with identical wires, gate count, rounds, and schedule. -/
def programToGateQuery {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) :
    GateQueryProgram lib LayerQuery wires where
  input := p.input
  prepare := p.prepare
  stages := p.stages.map fun s => ⟨s.layout, s.question verifiers, s.gates⟩
  output := p.output

/-- Maximum budget across all addresses of a `GateStage lib LayerQuery wires`. -/
def stageQueryBudget {G : Type} {lib : Library G} {wires : Nat}
    (s : GateStage lib LayerQuery wires) : Nat :=
  ((List.finRange (2 ^ s.layout.addressBits)).map fun idx =>
    (s.decode (binaryTranscript s.layout.addressBits idx.val)).budget).foldr max 0

/-- Maximum clock across all addresses of a `GateStage lib LayerQuery wires`. -/
def stageQueryClock {G : Type} {lib : Library G} {wires : Nat}
    (s : GateStage lib LayerQuery wires) : Nat :=
  ((List.finRange (2 ^ s.layout.addressBits)).map fun idx =>
    (s.decode (binaryTranscript s.layout.addressBits idx.val)).clock).foldr max 0

/-- Encodable description of an arbitrary `Relative.Verifier`. -/
abbrev RelativeVerifierCode := Relative.Code × (Nat →₀ Nat)

/-- Unpack a `RelativeVerifierCode` into a `Relative.Verifier`. -/
def unpackRelativeVerifier (c : RelativeVerifierCode) : Relative.Verifier :=
  ⟨c.1, ⟨⟨c.2⟩⟩⟩

/-- Pack a `Relative.Verifier` into a `RelativeVerifierCode`. -/
def packRelativeVerifier (V : Relative.Verifier) : RelativeVerifierCode :=
  (V.code, V.clock.toFinsupp.coeff)

/-- Single universal `VerifierLibrary` hosting every `Relative.Verifier` simultaneously
inside `UniformQuantumCircuit`. -/
def universalRelativeVerifierLibrary :
    VerifierLibrary RelativeVerifierCode (RelativeVerifierCode × Relative.Coherent.Frame) where
  step c := fun (_, f) =>
    match Relative.Coherent.resume (unpackRelativeVerifier c) f with
    | .halt b => .halt b
    | .continueAt d => .continueAt (c, d)
    | .choose y n => .choose (c, y) (c, n)
    | .ask w y n => .ask w (c, y) (c, n)
  initial c w := (c, (Relative.Coherent.library (unpackRelativeVerifier c)).initial () w)
  time c n := (unpackRelativeVerifier c).clock.eval n
  space c n := (unpackRelativeVerifier c).clock.eval n

/-- Pure syntactic `CircuitCode` emitted by `M : Relative.Coherent.Generator` on unary input `1^q`,
parameterized by an arity-lookup function `arityOf : Nat → Option Nat`. -/
def generatorGateCodes (M : Relative.Coherent.Generator) (w : Word)
    (arityOf : Nat → Option Nat) (n i : Nat) : List GateCode :=
  (List.range (M.size w)).filterMap fun j =>
    let data := M.record w i (j + 1) 0
    if Relative.Coherent.Generator.enabled data then
      let sym := M.field w data 1
      let sw := M.swaps w i (j + 1)
      let okSym := match arityOf sym with | some k => decide (k ≤ n) | none => false
      let okSw := sw.all fun p => decide (p.1 < n ∧ p.2 < n)
      if okSym && okSw then some (sym, sw) else none
    else none

def generatorBatchCode (M : Relative.Coherent.Generator) (w : Word)
    (arityOf : Nat → Option Nat) (n i : Nat) : Option BatchCode :=
  let data := M.record w i 0 0
  let wd := M.field w data 1
  let ab := M.field w data 2
  let sw := M.swaps w i 0
  let okSw := sw.all fun p => decide (p.1 < n ∧ p.2 < n)
  if Relative.Coherent.Generator.enabled data && decide (wd * ab + wd ≤ n) && okSw then
    let kind := if (Relative.read data 3).headD false then some 0 else none
    some (wd, ab, sw, kind, generatorGateCodes M w arityOf n i)
  else none

def generatorCircuitCode (M : Relative.Coherent.Generator)
    (arityOf : Nat → Option Nat) (q : Nat) : CircuitCode :=
  let w := List.replicate q true
  let init := M.initial w
  let n := init.length
  let out := M.field w (M.record w 0 0 0) 1
  (n, init,
    generatorGateCodes M w arityOf n 0,
    (List.range (M.size w)).filterMap (fun i => generatorBatchCode M w arityOf n (i + 1)),
    if out < n then some out else none)

/-- Specification witnessing that a `Relative.Coherent.Generator` faithfully realizes a
`CircuitCode` family `f : Nat → CircuitCode` on unary inputs `1^q` (reverse direction from
`UniformQuantumCircuit` to `Relative.Coherent.Generator` when the table is poly-time computable). -/
structure CircuitTableSpec (M : Relative.Coherent.Generator) (f : Nat → CircuitCode) : Prop where
  init_eq : ∀ q,
    let raw := f q
    let w := List.replicate q true
    M.initial w = raw.2.1 ∧
    (let out := M.field w (M.record w 0 0 0) 1
     (if out < raw.1 then some out else none) = raw.2.2.2.2)
  prepare_eq : ∀ q,
    let raw := f q
    let w := List.replicate q true
    (List.range (M.size w)).filterMap (fun j =>
      let data := M.record w 0 (j + 1) 0
      if Relative.Coherent.Generator.enabled data then some (M.field w data 1, M.swaps w 0 (j + 1)) else none) =
      raw.2.2.1
  stages_eq : ∀ q,
    let raw := f q
    let w := List.replicate q true
    (List.range (M.size w)).filterMap (fun i =>
      let data := M.record w (i + 1) 0 0
      if Relative.Coherent.Generator.enabled data then
        let gs := (List.range (M.size w)).filterMap fun j =>
          let gd := M.record w (i + 1) (j + 1) 0
          if Relative.Coherent.Generator.enabled gd then some (M.field w gd 1, M.swaps w (i + 1) (j + 1)) else none
        some (M.field w data 1, M.field w data 2, M.swaps w (i + 1) 0,
          if (Relative.read data 3).headD false then some 0 else none, gs)
      else none) = raw.2.2.2.1

/-- Flatten all populated `(i, j, k, bank)` records of a `CircuitCode` for table-driven execution. -/
def swapEntries (i j : Nat) (sw : WireCode) : List (Nat × Nat × Nat × Relative.Bank) :=
  (zipIdx 0 sw).map fun (k, (a, b)) =>
    (i, j, k + 1, [[true], List.replicate a true, List.replicate b true])

def gateListEntries (i : Nat) (gs : List GateCode) : List (Nat × Nat × Nat × Relative.Bank) :=
  (zipIdx 0 gs).flatMap fun (j, (sym, sw)) =>
    (i, j + 1, 0, [[true], List.replicate sym true]) :: swapEntries i (j + 1) sw

def circuitTableEntries (raw : CircuitCode) : List (Nat × Nat × Nat × Relative.Bank) :=
  let (wires, input, prepare, stages, output) := raw
  (0, 0, 0, [input, List.replicate (output.getD wires) true]) ::
    gateListEntries 0 prepare ++
    (zipIdx 0 stages).flatMap fun (i, (wd, ab, pl, kind, gs)) =>
      (i + 1, 0, 0, [[true], List.replicate wd true, List.replicate ab true, [kind.isSome]]) ::
        swapEntries (i + 1) 0 pl ++ gateListEntries (i + 1) gs

/-- Register-machine code starting at `base` that checks whether `regs[3] = 1^n` (keeping
originals in `regs[0..2]` and remaining copies in `regs[4], regs[5]`), jumping to `hit` if
equal and `miss` otherwise, consuming at most `2 * n + 1` steps and never revisiting a `pc`. -/
def matchUnaryReg3 (base hit miss : Nat) : Nat → Relative.Code
  | 0 => [.empty 3 hit miss]
  | n + 1 =>
    .empty 3 miss (base + 1) ::
      .go ⟨base + 2, [[.reg 0], [.reg 1], [.reg 2], [.tail 3], [.reg 4], [.reg 5]]⟩ ::
      matchUnaryReg3 (base + 2) hit miss n

def matchUnaryReg4 (base hit miss : Nat) : Nat → Relative.Code
  | 0 => [.empty 4 hit miss]
  | n + 1 =>
    .empty 4 miss (base + 1) ::
      .go ⟨base + 2, [[.reg 0], [.reg 1], [.reg 2], [.reg 3], [.tail 4], [.reg 5]]⟩ ::
      matchUnaryReg4 (base + 2) hit miss n

def matchUnaryReg5 (base hit miss : Nat) : Nat → Relative.Code
  | 0 => [.empty 5 hit miss]
  | n + 1 =>
    .empty 5 miss (base + 1) ::
      .go ⟨base + 2, [[.reg 0], [.reg 1], [.reg 2], [.reg 3], [.reg 4], [.tail 5]]⟩ ::
      matchUnaryReg5 (base + 2) hit miss n

/-- Compile one `(i, j, k, bank)` dispatch block starting at `base`; on match, loads `bank`
and jumps to `haltPc = 1`; on miss, jumps to `base + block.length`. -/
def dispatchEntryCode (base : Nat) (e : Nat × Nat × Nat × Relative.Bank) : Relative.Code :=
  let (i, j, k, bank) := e
  let pcI := base + 1
  let pcJ := pcI + (2 * i + 1)
  let pcK := pcJ + (2 * j + 1)
  let pcHit := pcK + (2 * k + 1)
  let pcMiss := pcHit + 1
  [.go ⟨pcI, [[.reg 0], [.reg 1], [.reg 2], [.reg 0], [.reg 1], [.reg 2]]⟩] ++
    matchUnaryReg3 pcI pcJ pcMiss i ++
    matchUnaryReg4 pcJ pcK pcMiss j ++
    matchUnaryReg5 pcK pcHit pcMiss k ++
    [.go ⟨1, bank.map fun w => [.lit w]⟩]

def dispatchEntriesCode (base : Nat) : List (Nat × Nat × Nat × Relative.Bank) → Relative.Code
  | [] => [.go ⟨1, []⟩]
  | e :: rest =>
    let blk := dispatchEntryCode base e
    blk ++ dispatchEntriesCode (base + blk.length) rest

/-- Concrete `Relative.Coherent.Generator` program returning `bank` on `(w, 1^i, 1^j, 1^k)` for
every entry `(i, j, k, bank)` of `raw`, and `[]` otherwise. -/
def singleCircuitProgram (raw : CircuitCode) : Relative.Code :=
  .go ⟨2, [[.reg 1], [.reg 2], [.reg 3]]⟩ :: .halt [] ::
    dispatchEntriesCode 2 (circuitTableEntries raw)

def entriesMaxDim (es : List (Nat × Nat × Nat × Relative.Bank)) : Nat :=
  (es.map fun (i, j, k, bank) =>
    max i (max j (max k ((bank.map List.length).foldr max 0)))).foldr max 0

/-- Reverse translation (fixed-circuit): concrete `Relative.Coherent.Generator` whose table
faithfully emits a given `CircuitCode` on every input `w` (in particular every `1^q`). -/
def singleCircuitGenerator (V : Relative.Verifier) (raw : CircuitCode) :
    Relative.Coherent.Generator :=
  let es := circuitTableEntries raw
  let prog := singleCircuitProgram raw
  { program := prog
    degree := entriesMaxDim es + prog.length + raw.1 + 4
    verifier := V }

end CrossModelTranslations

end NPOracle.OracleDiagonal.QuantumTranslate
