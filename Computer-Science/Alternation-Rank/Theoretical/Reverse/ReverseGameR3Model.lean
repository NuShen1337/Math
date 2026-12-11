import Theoretical.Reverse.ReverseGameR2Model
import Theoretical.Rank.KrentelClassModel
import Theoretical.Machines.BitOracle.BitOracleTimeModel

namespace NPOracle.ReverseGame

open ThresholdEncoding ActualRankEncoding SATQueryCertificate

/-! ### R3: Concrete `GameToRank` compiler, round-trip, hooks, and exact value functions -/

/-- Exact query count of `compileGameToRank Γ`: `c + (f + a)` with `c = r + 1`,
`f = 1 + (q₁ + q₂)`, `a = 2 * a₁ + 2 * a₂` (numerically `r + 2 + q₁ + q₂ + 2 * (a₁ + a₂)`). -/
abbrev gameQueryCount (r q₁ q₂ a₁ a₂ : Nat) : Nat :=
  (r + 1) + ((1 + (q₁ + q₂)) + (2 * a₁ + 2 * a₂))

/-- Guard predicate on explicit `Fin (2 * a₁ + 2 * a₂)` reply indices and
`Fin (1 + (q₁ + q₂))` feature indices: feature `0` is the active flag guarding all replies,
features `1 .. q₁` guard prover 1 replies `0 .. 2 * a₁ - 1`, and features
`1 + q₁ .. q₁ + q₂` guard prover 2 replies `2 * a₁ .. 2 * a₁ + 2 * a₂ - 1`. -/
def gameGuardBool (q₁ q₂ a₁ a₂ : Nat) (x : Fin (2 * a₁ + 2 * a₂)) (y : Fin (1 + (q₁ + q₂))) : Bool :=
  if y.val = 0 then true
  else if x.val < 2 * a₁ then decide (y.val < 1 + q₁)
  else decide (1 + q₁ ≤ y.val)

def gameGuardProp (q₁ q₂ a₁ a₂ : Nat) (x : Fin (2 * a₁ + 2 * a₂)) (y : Fin (1 + (q₁ + q₂))) : Prop :=
  gameGuardBool q₁ q₂ a₁ a₂ x y = true

/-- Explicit Boolean `CertificateVerifier.Signs` matching `ClockedLayout.graph (gameGuardProp ...)`. -/
def gameSigns (r q₁ q₂ a₁ a₂ : Nat) : CertificateVerifier.Signs (gameQueryCount r q₁ q₂ a₁ a₂) where
  positive i j :=
    let c := r + 1
    let f := 1 + (q₁ + q₂)
    if hi : c + f ≤ i.val then
      if hj : c ≤ j.val ∧ j.val < c + f then
        gameGuardBool q₁ q₂ a₁ a₂ ⟨i.val - (c + f), by have := i.isLt; dsimp [c, f, gameQueryCount] at this ⊢; omega⟩ ⟨j.val - c, by dsimp [c, f] at hj ⊢; omega⟩
      else false
    else false
  negative i j :=
    let c := r + 1
    let f := 1 + (q₁ + q₂)
    if j.val < c ∧ i.val < c + f then true
    else if hi : c + f ≤ i.val then
      if hj : c ≤ j.val ∧ j.val < c + f then
        gameGuardBool q₁ q₂ a₁ a₂ ⟨i.val - (c + f), by have := i.isLt; dsimp [c, f, gameQueryCount] at this ⊢; omega⟩ ⟨j.val - c, by dsimp [c, f] at hj ⊢; omega⟩
      else false
    else false

/-- Final acceptance formula of `compileGameToRank Γ`: checks `phase = false`, active flag `true`,
every feature question bit matches the embedded `question₁`/`question₂` circuit output,
every dual-rail reply pair satisfies `r_{2i+1} = !r_{2i}`, and the embedded `accept` wire is `true`. -/
def gameOutputFormula (r q₁ q₂ a₁ a₂ tot : Nat)
    (hdim : gameQueryCount r q₁ q₂ a₁ a₂ ≤ tot)
    (qw1 : Fin q₁ → Fin tot) (qw2 : Fin q₂ → Fin tot) (aw : Fin tot) :
    UnboundedFormula (Fin tot) :=
  let c := r + 1
  let f := 1 + (q₁ + q₂)
  let phaseZero : UnboundedFormula (Fin tot) := .neg (.input ⟨r, by dsimp [gameQueryCount] at hdim; omega⟩)
  let activeOne : UnboundedFormula (Fin tot) := .input ⟨c, by dsimp [c, gameQueryCount] at hdim ⊢; omega⟩
  let matchQ1 : UnboundedFormula (Fin tot) := .all fun i : Fin q₁ =>
    .agree (.input ⟨c + 1 + i.val, by dsimp [c, gameQueryCount] at hdim ⊢; omega⟩) (.input (qw1 i))
  let matchQ2 : UnboundedFormula (Fin tot) := .all fun j : Fin q₂ =>
    .agree (.input ⟨c + 1 + q₁ + j.val, by dsimp [c, gameQueryCount] at hdim ⊢; omega⟩) (.input (qw2 j))
  let rail1 : UnboundedFormula (Fin tot) := .all fun i : Fin a₁ =>
    .xor (.input ⟨c + f + 2 * i.val, by dsimp [c, f, gameQueryCount] at hdim ⊢; omega⟩)
         (.input ⟨c + f + 2 * i.val + 1, by dsimp [c, f, gameQueryCount] at hdim ⊢; omega⟩)
  let rail2 : UnboundedFormula (Fin tot) := .all fun j : Fin a₂ =>
    .xor (.input ⟨c + f + 2 * a₁ + 2 * j.val, by dsimp [c, f, gameQueryCount] at hdim ⊢; omega⟩)
         (.input ⟨c + f + 2 * a₁ + 2 * j.val + 1, by dsimp [c, f, gameQueryCount] at hdim ⊢; omega⟩)
  .both (.both phaseZero activeOne)
    (.both (.both matchQ1 matchQ2)
      (.both (.both rail1 rail2) (.input aw)))

def gameOutputCircuit (Γ : SuccinctTwoProverGame) :
    BooleanCircuit (gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂) :=
  let n := gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂
  let c := Γ.r + 1
  let f := 1 + (Γ.q₁ + Γ.q₂)
  let B0 := CircuitBody.empty n
  let argQ1 : Fin Γ.q₁ → Fin Γ.r → Fin (n + B0.gateCount) :=
    fun _ k => ⟨k.val, by dsimp [B0, n, gameQueryCount, CircuitBody.empty]; omega⟩
  let B1 := B0.embedFamily Γ.question₁ argQ1
  let qw1 := B0.embedFamilyOut Γ.question₁ argQ1
  let argQ2 : Fin Γ.q₂ → Fin Γ.r → Fin (n + B1.gateCount) :=
    fun _ k => ⟨k.val, by dsimp [n, gameQueryCount]; omega⟩
  let B2 := B1.embedFamily Γ.question₂ argQ2
  let qw2 := B1.embedFamilyOut Γ.question₂ argQ2
  let argAcc : Fin (Γ.r + Γ.a₁ + Γ.a₂) → Fin (n + B2.gateCount) := fun k =>
    ⟨if k.val < Γ.r then k.val
     else if k.val < Γ.r + Γ.a₁ then c + f + 2 * (k.val - Γ.r)
     else c + f + 2 * Γ.a₁ + 2 * (k.val - (Γ.r + Γ.a₁)),
      by dsimp [n, c, f, gameQueryCount]; split <;> [omega; split <;> omega]⟩
  let B3 := B2.embed Γ.accept argAcc
  let aw := B2.embedOut Γ.accept argAcc
  have h12 : B1.gateCount ≤ B2.gateCount := by
    change B1.gateCount ≤ (B1.embedFamilyAux _ _).val.gateCount
    rw [(B1.embedFamilyAux _ _).property]; omega
  have h23 : B2.gateCount ≤ B3.gateCount := by dsimp [B3, CircuitBody.embed]; omega
  let p := gameOutputFormula Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂ (n + B3.gateCount) (by omega)
    (fun i => (qw1 i).castLE (show n + (B0.embedFamily Γ.question₁ argQ1).gateCount ≤ n + B3.gateCount from by
      change n + B1.gateCount ≤ n + B3.gateCount; omega))
    (fun j => (qw2 j).castLE (show n + (B1.embedFamily Γ.question₂ argQ2).gateCount ≤ n + B3.gateCount from by
      change n + B2.gateCount ≤ n + B3.gateCount; omega))
    aw
  let B4 := B3.push p
  B4.finish (B3.lastWire p)

/-- Standalone computable `GameToRank` compiler from a succinct two-prover game to a
`GlobalRankEncoding.Instance` with exact rank `2 * M`. -/
def compileGameToRank (Γ : SuccinctTwoProverGame) (K : Nat) : GlobalRankEncoding.Instance where
  queries := gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂
  signs := gameSigns Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂
  outputCircuit := gameOutputCircuit Γ
  threshold := K

def compileGameToRankBits (bits : List Bool) : List Bool :=
  match readGame bits with
  | some Γ => GlobalRankEncoding.encodeInstance (compileGameToRank Γ 0)
  | none => []

/-- Full R3 round-trip `I ↦ C(G, g) ↦ Γ_{C, q-1} ↦ (G', g')`. For `q ≥ 1`, `queries = 12 * q + 2`. -/
def roundTrip (I : GlobalRankEncoding.Instance) : GlobalRankEncoding.Instance :=
  compileGameToRank (compileConflictGame (compileGlobalBlockGraph I) (I.queries - 1)) 0

def roundTripBits (bits : List Bool) : List Bool :=
  match GlobalRankEncoding.readInstance bits with
  | some I => GlobalRankEncoding.encodeInstance (roundTrip I)
  | none => []

/-- Clean abstract interface for plugging an external `GameToRank` compiler (e.g. from `GameComplexity*`). -/
structure GameToRankCompiler where
  compile : SuccinctTwoProverGame → Nat → GlobalRankEncoding.Instance
  rank_eq : ∀ Γ K M, Γ.OptimalCount M →
    IsRank (compile Γ K).signs.graph (compile Γ K).outputCircuit.eval
      (topSystem (compile Γ K).queries) (2 * M)
  computes : BitEmit.Computes (fun w =>
    match readGame w with
    | some Γ => GlobalRankEncoding.encodeInstance (compile Γ 0)
    | none => [])

/-- Clean abstract interface for a probe-preserving wrapper into `ActualRankEncoding.Instance`
(instantiated from `GameComplexity*` so `μ(F', g') = A(G', g') = 2 * M`). -/
structure ProbePreservingCompiler where
  wrap : SuccinctTwoProverGame → ActualRankEncoding.Instance
  respects : ∀ Γ, Respects (wrap Γ).signs.graph (wrap Γ).system
  rank_eq : ∀ Γ M, Γ.OptimalCount M →
    IsRank (wrap Γ).signs.graph (wrap Γ).outputCircuit.eval (wrap Γ).system (2 * M)
  optRank_eq : ∀ Γ M, Γ.OptimalCount M →
    IsOptimalCertifiedRank (wrap Γ).system (wrap Γ).outputCircuit.eval (2 * M)
  computes : BitEmit.Computes (fun w =>
    match readGame w with
    | some Γ => ActualRankEncoding.encodeInstance (wrap Γ)
    | none => [])

/-! ### Exact integer-valued functions (canonical `encodeNat`, `[]` on malformed) -/

noncomputable def exactRankVal {n : Nat} (G : SignedDAG n) (g : Transcript n → Bool) (H : System n) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ k, IsRank G g H k then Classical.choose h else 0

noncomputable def exactGlobalRankVal (I : GlobalRankEncoding.Instance) : Nat :=
  exactRankVal I.signs.graph I.outputCircuit.eval (topSystem I.queries)

noncomputable def exactActualRankVal (I : ActualRankEncoding.Instance) : Nat :=
  letI := Classical.propDecidable
  if Respects I.signs.graph I.system then
    exactRankVal I.signs.graph I.outputCircuit.eval I.system
  else 0

noncomputable def exactGlobalRank (w : List Bool) : List Bool :=
  match GlobalRankEncoding.readInstance w with
  | some I => encodeNat (exactGlobalRankVal I)
  | none => []

noncomputable def exactActualRank (w : List Bool) : List Bool :=
  match ActualRankEncoding.readInstance w with
  | some I => encodeNat (exactActualRankVal I)
  | none => []

noncomputable def exactSuccinctAlpha (w : List Bool) : List Bool :=
  match readGraph w with
  | some G => encodeNat G.alpha
  | none => []

noncomputable def exactTotalAlpha (w : List Bool) : List Bool :=
  match readTotalGraph w with
  | some G => encodeNat G.alpha
  | none => []

noncomputable def exactGameCount (w : List Bool) : List Bool :=
  match readGame w with
  | some Γ => encodeNat Γ.optCount
  | none => []

end NPOracle.ReverseGame
