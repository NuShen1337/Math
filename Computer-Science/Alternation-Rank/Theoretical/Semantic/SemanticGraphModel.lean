import Statement
import Theoretical.Rank.ActualRankEncodingModel
import Theoretical.Machines.BitOracle.BitEmitModel
import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Hierarchy.Toda.TodaSecondLevelModel
import Theoretical.Rank.KrentelClassModel
import Paper.CompressionModel
import Theoretical.Rank.RankProgramModel
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-! Definitions for semantic dependency graphs, explicit polynomial-size
NP-verifier systems, decision/optimization languages, and syntactic/witness
interfaces (§15, E1–E7). -/

namespace NPOracle.SemanticGraph

open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open CertificateVerifier BitOracleTime TodaExistential.Timed

/-- An explicit system of `q` polynomial-size NP verifier circuits sharing a
common witness width `witnessBits`. Circuit `verify i` takes the `i` earlier
answers followed by `witnessBits` witness bits. -/
structure RawSystem where
  q : Nat
  witnessBits : Nat
  verify : (i : Fin q) → BooleanCircuit (i.val + witnessBits)

namespace RawSystem

def system (F : RawSystem) : System F.q :=
  fun i h => ∃ w : Transcript F.witnessBits, (F.verify i).eval (Fin.append h w) = true

def encode (F : RawSystem) : List Bool :=
  unary F.q ++ unary F.witnessBits ++
    frameWords (List.ofFn fun i => encodeCircuit (F.verify i))

def decodeCircuits (base w : Nat) : (k : Nat) → List (List Bool) →
    Option ((i : Fin k) → BooleanCircuit (base + i.val + w))
  | 0, [] => some fun i => i.elim0
  | k + 1, c :: cs => do
    let (hd, tail) ← readCircuit (base + 0 + w) c
    if tail.isEmpty then
      let tl ← decodeCircuits (base + 1) w k cs
      pure fun i =>
        Fin.cases (motive := fun j : Fin (k + 1) => BooleanCircuit (base + j.val + w)) hd
          (fun j => cast (by congr 1; simp; omega) (tl j)) i
    else none
  | _, _ => none

def decode (bits : List Bool) : Option RawSystem := do
  let (q, r1) ← readUnary bits
  let (w, r2) ← readUnary r1
  let ws ← readFrameWords r2
  let cs ← decodeCircuits 0 w q ws
  pure ⟨q, w, fun i => cast (by simp) (cs i)⟩

/-- Output projection reading the last query bit (defaulting to `false` if `q = 0`). -/
def lastBit {q : Nat} (x : Transcript q) : Bool :=
  if h : 0 < q then x ⟨q - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else false

end RawSystem

/-- Empty signed graph on `q` vertices. -/
def emptySigns (q : Nat) : Signs q where
  positive _ _ := false
  negative _ _ := false

/-- Complete signed graph on `q` vertices (both signs on every pair `j < i`). -/
def fullSigns (q : Nat) : Signs q where
  positive _ _ := true
  negative _ _ := true

/-- Pointwise intersection of two finite signed graphs. -/
def interSigns {q : Nat} (G H : Signs q) : Signs q where
  positive i j := G.positive i j && H.positive i j
  negative i j := G.negative i j && H.negative i j

/-- Remove a single directed sign from a finite signed graph. -/
def eraseSign {q : Nat} (G : Signs q) (i : Fin q) (j : Fin i.val) (isPos : Bool) : Signs q where
  positive a b := G.positive a b && !(isPos && decide (a.val = i.val ∧ b.val = j.val))
  negative a b := G.negative a b && !(!isPos && decide (a.val = i.val ∧ b.val = j.val))

/-- Inclusion on signed DAGs. -/
def SubDAG {q : Nat} (G H : SignedDAG q) : Prop :=
  (∀ i j, G.pos i j → H.pos i j) ∧ (∀ i j, G.neg i j → H.neg i j)

/-- Strict inclusion on signed DAGs. -/
def StrictSubDAG {q : Nat} (G H : SignedDAG q) : Prop :=
  SubDAG G H ∧ ¬ SubDAG H G

/-- Total number of signs in `G` (a dual-signed edge contributes `2`). -/
def signCount {q : Nat} (G : Signs q) : Nat :=
  ∑ i : Fin q, ∑ j : Fin i.val, ((if G.positive i j then 1 else 0) + (if G.negative i j then 1 else 0))

/-- Number of signs in an arbitrary `SignedDAG`. -/
noncomputable def dagSignCount {q : Nat} (G : SignedDAG q) : Nat :=
  letI := Classical.propDecidable
  ∑ i : Fin q, ∑ j : Fin i.val, ((if G.pos i j then 1 else 0) + (if G.neg i j then 1 else 0))

/-- Update a single coordinate of a history `p`. -/
def updateHistory {q : Nat} {i : Fin q} (p : History i) (j : Fin i.val) (b : Bool) : History i :=
  fun k => if k = j then b else p k

/-- Exact existence of a positive single-coordinate semantic influence from `j` to `i`. -/
def HasPosSign {q : Nat} (F : System q) (i : Fin q) (j : Fin i.val) : Prop :=
  ∃ p : History i, ¬ F i (updateHistory p j false) ∧ F i (updateHistory p j true)

/-- Exact existence of a negative single-coordinate semantic influence from `j` to `i`. -/
def HasNegSign {q : Nat} (F : System q) (i : Fin q) (j : Fin i.val) : Prop :=
  ∃ p : History i, F i (updateHistory p j false) ∧ ¬ F i (updateHistory p j true)

/-- The canonical minimum full-history signed DAG of `F`. -/
def minSignGraph {q : Nat} (F : System q) : SignedDAG q where
  pos := HasPosSign F
  neg := HasNegSign F

/-- Boolean-valued representation of `minSignGraph F`. -/
noncomputable def minSigns {q : Nat} (F : System q) : Signs q where
  positive i j := @decide (HasPosSign F i j) (Classical.propDecidable _)
  negative i j := @decide (HasNegSign F i j) (Classical.propDecidable _)

/-- Canonical weight `w_i = 1 + ∑_{j ∈ D(i)} w_j` from the paper. -/
noncomputable def nodeWeight {q : Nat} (G : SignedDAG q) (i : Fin q) : Nat :=
  letI := Classical.propDecidable
  1 + total fun j => if _h : Derived G i j then nodeWeight G j else 0
termination_by q - i.val
decreasing_by have := derived_lt _h; omega

/-- Total canonical weight `W(G) = ∑_i w_i`. -/
noncomputable def canonicalWeight {q : Nat} (G : SignedDAG q) : Nat :=
  total (nodeWeight G)

/-- Global alternation rank `A(G, g)` over all `G`-compatible systems. -/
noncomputable def globalRank {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool) : Nat :=
  letI := Classical.propDecidable
  ((List.range (2 ^ q)).filter fun k => decide (RankAtLeast G g (topSystem q) k)).foldl max 0

/-- Deterministic polynomial time on bit strings. -/
def InP (L : List Bool → Prop) : Prop :=
  BitEmit.Computes fun w => [characteristic L w]

/-- Bounded-error probabilistic polynomial time on bit strings. -/
def InBPP (L : List Bool → Prop) : Prop :=
  ∃ (G : Generator) (coins : Polynomial Nat), ∀ w : List Bool,
    ∃ out : Transcript (coins.eval w.length) → Bool,
      (∀ t, G.generate (beforeInput w t) = [out t]) ∧
      3 * eventCount (Transcript (coins.eval w.length)) (fun t => out t ≠ characteristic L w) ≤
        Fintype.card (Transcript (coins.eval w.length))

/-- Functions computable in deterministic polynomial time with one nonadaptive
parallel batch of queries to a single `Σ₂ᴾ` oracle. -/
def InFPParallelSigmaTwo (f : List Bool → List Bool) : Prop :=
  ∃ O, InSigmaTwo O ∧ ∃ (gen post : Generator), ∀ w : List Bool,
    ∃ qs : List (List Bool),
      gen.generate w = frameWords qs ∧
      f w = post.generate (frame w (qs.map (characteristic O)))

/-- Polynomial-time many-one reduction. -/
def ManyOneReduces (L₁ L₂ : List Bool → Prop) : Prop :=
  ∃ G : Generator, ∀ w : List Bool, L₁ w ↔ L₂ (G.generate w)

/-- Polynomial-time metric reduction (reusing `Krentel.MetricReduction`). -/
abbrev MetricReduces := Krentel.MetricReduction

/-- Encoded extraction of the unique minimum full-history graph (`[]` on malformed input). -/
noncomputable def minGraphBits (bits : List Bool) : List Bool :=
  match RawSystem.decode bits with
  | none => []
  | some F => encodeSigns (minSigns F.system)

/-- Exact query count for nonadaptive extraction: all ordered pairs `j < i`, both signs. -/
def minGraphQueryCount (F : RawSystem) : Nat := F.q * (F.q - 1)

/-- Query encoding for single-sign existence `(F, i, j)`. -/
def encodeSignQuery (F : RawSystem) (i j : Nat) : List Bool :=
  frame F.encode (unary i ++ unary j)

def decodeSignQuery (bits : List Bool) : Option (Σ F : RawSystem, Σ i : Fin F.q, Fin i.val) := do
  let (len, r0) ← readUnary bits
  if len ≤ r0.length then
    let F ← RawSystem.decode (r0.take len)
    let (i, r1) ← readUnary (r0.drop len)
    let (j, r2) ← readUnary r1
    if r2.isEmpty then
      if hi : i < F.q then
        if hj : j < i then some ⟨F, ⟨i, hi⟩, ⟨j, hj⟩⟩ else none
      else none
    else none
  else none

/-- E1: language of tuples `(F, i, j)` with a positive semantic sign `j → i`. -/
def SignExistsPos (bits : List Bool) : Prop :=
  ∃ q, decodeSignQuery bits = some q ∧ HasPosSign q.1.system q.2.1 q.2.2

/-- E1: language of tuples `(F, i, j)` with a negative semantic sign `j → i`. -/
def SignExistsNeg (bits : List Bool) : Prop :=
  ∃ q, decodeSignQuery bits = some q ∧ HasNegSign q.1.system q.2.1 q.2.2

/-- Encoding of a pair `(F, G)` where `G` is a finite signed graph on `F.q` vertices. -/
def encodeGraphInstance (F : RawSystem) (G : Signs F.q) : List Bool :=
  frame F.encode (encodeSigns G)

def decodeGraphInstance (bits : List Bool) : Option (Σ F : RawSystem, Signs F.q) := do
  let (len, r0) ← readUnary bits
  if len ≤ r0.length then
    let F ← RawSystem.decode (r0.take len)
    let gBits := r0.drop len
    if gBits.length = 2 * (F.q * F.q) then
      some ⟨F, readSigns F.q gBits⟩
    else none
  else none

/-- E1: full-history validity `Respects G F`. -/
def FullValid (bits : List Bool) : Prop :=
  ∃ inst, decodeGraphInstance bits = some inst ∧ Respects inst.2.graph inst.1.system

/-- E5: certificate-preserving (relative) validity `RelativeValid G F`. -/
def RelValid (bits : List Bool) : Prop :=
  ∃ inst, decodeGraphInstance bits = some inst ∧ RelativeValid inst.2.graph inst.1.system

/-- E4: encoding of a query `(F, G, i, p)` to the minimal monotone completion `Completion G F`. -/
def encodeCompletionQuery (F : RawSystem) (G : Signs F.q) (i : Fin F.q) (p : History i) : List Bool :=
  frame (encodeGraphInstance F G) (unary i.val ++ List.ofFn p)

def decodeCompletionQuery (bits : List Bool) :
    Option (Σ F : RawSystem, Σ _G : Signs F.q, Σ i : Fin F.q, History i) := do
  let (len, r0) ← readUnary bits
  if len ≤ r0.length then
    let ⟨F, G⟩ ← decodeGraphInstance (r0.take len)
    let (i, pBits) ← readUnary (r0.drop len)
    if hi : i < F.q then
      if hp : pBits.length = i then
        some ⟨F, G, ⟨i, hi⟩, fun j => pBits.get (j.cast hp.symm)⟩
      else none
    else none
  else none

/-- E4: membership language of the uniform minimal monotone completion. -/
def CompletionLang (bits : List Bool) : Prop :=
  ∃ q, decodeCompletionQuery bits = some q ∧ Completion q.2.1.graph q.1.system q.2.2.1 q.2.2.2

/-- E6: encoding of `(F, K)` with `K` encoded in binary. -/
def encodeMinCertQuery (F : RawSystem) (K : Nat) : List Bool :=
  frame F.encode (encodeNat K)

def decodeMinCertQuery (bits : List Bool) : Option (RawSystem × Nat) := do
  let (len, r0) ← readUnary bits
  if len ≤ r0.length then
    let F ← RawSystem.decode (r0.take len)
    some (F, readNat (r0.drop len))
  else none

/-- E6: unconstrained minimum certificate-preserving graph decision problem (`K` in binary). -/
def MinCertGraph (bits : List Bool) : Prop :=
  ∃ q, decodeMinCertQuery bits = some q ∧
    ∃ G : Signs q.1.q, RelativeValid G.graph q.1.system ∧ signCount G ≤ q.2

/-- §E.7.1: prefix-extension version of `MinCertGraph` for `Σ₃ᴾ` self-reduction. -/
def encodeMinCertPrefixQuery (F : RawSystem) (K : Nat) (pref : List Bool) : List Bool :=
  frame (encodeMinCertQuery F K) pref

def MinCertGraphPrefix (bits : List Bool) : Prop :=
  ∃ (F : RawSystem) (K : Nat) (pref : List Bool),
    bits = encodeMinCertPrefixQuery F K pref ∧
    ∃ G : Signs F.q, RelativeValid G.graph F.system ∧ signCount G ≤ K ∧
      pref <+: encodeSigns G

/-- Fixed-length (`3 * q`) bit encoding of an RV counterexample `(i, x, y)`.
The first `q` bits are unary-padded `replicate i true ++ replicate (q - i) false`,
followed by `x : Transcript q` and `y : Transcript q`. -/
def encodeCounterexample {q : Nat} (i : Fin q) (x y : Transcript q) : List Bool :=
  List.ofFn (fun k : Fin q => decide (k.val < i.val)) ++ List.ofFn x ++ List.ofFn y

/-- Predicate that `(i, x, y)` witnesses `¬ RelativeValid G F`. -/
def IsRVCounterexample {q : Nat} (F : System q) (G : SignedDAG q)
    (i : Fin q) (x y : Transcript q) : Prop :=
  CertifiedBefore F x i.val ∧ CertifiedBefore F y i.val ∧
    LocalLE G i (history x i) (history y i) ∧
    F i (history x i) ∧ ¬ F i (history y i)

/-- §E.7.1: prefix-extension encoding `(F, G, pref)` for counterexample search. -/
def encodeCounterexamplePrefix (F : RawSystem) (G : Signs F.q) (pref : List Bool) : List Bool :=
  frame (encodeGraphInstance F G) pref

/-- §E.7.1: language deciding whether `pref` extends to an RV counterexample for `(F, G)`. -/
def CounterexamplePrefix (bits : List Bool) : Prop :=
  ∃ (F : RawSystem) (G : Signs F.q) (pref : List Bool),
    bits = encodeCounterexamplePrefix F G pref ∧
    ∃ (i : Fin F.q) (x y : Transcript F.q),
      IsRVCounterexample F.system G.graph i x y ∧
      pref <+: encodeCounterexample i x y

/-- §E.7.1: self-reduction finding a counterexample bitstring of length `3 * F.q`
whenever `¬ RelativeValid G F`. -/
noncomputable def searchCounterexampleAux (F : RawSystem) (G : Signs F.q) : Nat → List Bool
  | 0 => []
  | s + 1 =>
    let pref := searchCounterexampleAux F G s
    letI := Classical.propDecidable
    pref ++ [decide (CounterexamplePrefix (encodeCounterexamplePrefix F G (pref ++ [true])))]

/-- §E.7.1: canonical ordering of all directed sign labels `(i, j, isPos)` with `j < i < q`. -/
def allSignLabels (q : Nat) : List (Σ i : Fin q, Fin i.val × Bool) :=
  (List.finRange q).flatMap fun i =>
    (List.finRange i.val).flatMap fun j =>
      [⟨i, (j, true)⟩, ⟨i, (j, false)⟩]

/-- §E.7.1: one-pass greedy deletion from the complete graph using `RelValid` queries. -/
noncomputable def greedyDeleteLoop (F : RawSystem) :
    List (Σ i : Fin F.q, Fin i.val × Bool) → Signs F.q → Signs F.q
  | [], G => G
  | lbl :: rest, G =>
    let cand := eraseSign G lbl.1 lbl.2.1 lbl.2.2
    letI := Classical.propDecidable
    if RelativeValid cand.graph F.system then
      greedyDeleteLoop F rest cand
    else
      greedyDeleteLoop F rest G

noncomputable def greedyDelete (F : RawSystem) : Signs F.q :=
  greedyDeleteLoop F (allSignLabels F.q) (fullSigns F.q)

/-- E3: QBF-controlled exponential-gap system parameterized by `E : Transcript n → Prop`. -/
def gapSystem {n : Nat} (k : Nat) (E : Transcript n → Prop) : System (n + k) :=
  fun i h =>
    if _ : i.val < n then True
    else
      E (fun a => h ⟨a.val, by omega⟩) ∨
        ∀ (j : Fin k), (_ : n + j.val < i.val) → h ⟨n + j.val, ‹_›⟩ = false

/-- E3: explicit `RawSystem` realizing `gapSystem k (fun x => ∃ y, φ(x, y) = true)`. -/
def gapRaw {nx ny : Nat} (k : Nat) (φ : UnboundedFormula (Fin (nx + ny))) : RawSystem where
  q := nx + k
  witnessBits := ny
  verify i :=
    if h : i.val < nx then
      BooleanCircuit.constant (i.val + ny) true
    else
      let r := i.val - nx
      let eForm : UnboundedFormula (Fin (i.val + ny)) :=
        φ.renameInputs fun a =>
          if ha : a.val < nx then ⟨a.val, by omega⟩
          else ⟨i.val + (a.val - nx), by omega⟩
      let norForm : UnboundedFormula (Fin (i.val + ny)) :=
        .all fun j : Fin r => .neg (.input ⟨nx + j.val, by omega⟩)
      BooleanCircuit.ofFormula (eForm.either norForm)

/-- E5: 4-query witness of non-unique minimum certificate-preserving graphs:
`d1, d2` constant true, `H = [d1 = d2]`, `f = H ∧ ¬ d1 ∧ ¬ d2`. -/
def nonUniqueRaw : RawSystem where
  q := 4
  witnessBits := 0
  verify i :=
    match i with
    | ⟨0, _⟩ => BooleanCircuit.constant 0 true
    | ⟨1, _⟩ => BooleanCircuit.constant 1 true
    | ⟨2, _⟩ => BooleanCircuit.ofFormula (.agree (.input (0 : Fin 2)) (.input (1 : Fin 2)))
    | ⟨3, _⟩ => BooleanCircuit.ofFormula
        (.both (.input (2 : Fin 3))
          (.both (.neg (.input (0 : Fin 3))) (.neg (.input (1 : Fin 3)))))

def nonUniqueG1 : Signs 4 where
  positive i j := (i.val == 2 && (j.val == 0 || j.val == 1)) || (i.val == 3 && j.val == 2)
  negative i j := (i.val == 2 && (j.val == 0 || j.val == 1)) || (i.val == 3 && j.val == 0)

def nonUniqueG2 : Signs 4 where
  positive i j := (i.val == 2 && (j.val == 0 || j.val == 1)) || (i.val == 3 && j.val == 2)
  negative i j := (i.val == 2 && (j.val == 0 || j.val == 1)) || (i.val == 3 && j.val == 1)

/-- E7: explicit `RawSystem` matching `CompressionGap.uncompressed k`. -/
def compressionGapRaw (k : Nat) : RawSystem where
  q := k + 1
  witnessBits := 0
  verify i :=
    if h : i.val = 0 then
      BooleanCircuit.constant (i.val + 0) false
    else
      let r := i.val - 1
      let notCtrl : UnboundedFormula (Fin (i.val + 0)) := .neg (.input ⟨0, by omega⟩)
      let norData : UnboundedFormula (Fin (i.val + 0)) :=
        .all fun j : Fin r => .neg (.input ⟨j.val + 1, by omega⟩)
      BooleanCircuit.ofFormula (notCtrl.either norData)

/-- §E.7.2: syntactic polarity occurrence of input `j` under negation parity `neg`
(`false` = positive/even, `true` = negative/odd). Returns `(mayPos, mayNeg)`. -/
def formulaPolarity {m : Nat} (neg : Bool) : UnboundedFormula (Fin m) → Fin m → Bool × Bool
  | .literal _, _ => (false, false)
  | .input i, j => if i = j then (!neg, neg) else (false, false)
  | .neg p, j => formulaPolarity (!neg) p j
  | .all args, j | .any args, j =>
    ((List.finRange _).any fun k => (formulaPolarity neg (args k) j).1,
     (List.finRange _).any fun k => (formulaPolarity neg (args k) j).2)

/-- §E.7.2: syntactic polarity of wire `w < n + k` in `C` with respect to input `j < n`. -/
def circuitPrefixPolarity {n : Nat} (C : BooleanCircuit n) :
    (k : Nat) → k ≤ C.gateCount → Fin (n + k) → Fin n → Bool × Bool
  | 0, _, w, j => if w = j then (true, false) else (false, false)
  | k + 1, hk, w, j =>
    let prev := circuitPrefixPolarity C k (Nat.le_of_succ_le hk)
    if hw : w.val < n + k then prev ⟨w.val, hw⟩ j
    else
      let g := C.gate ⟨k, hk⟩
      ((List.finRange (n + k)).any fun u =>
          let (gp, gn) := formulaPolarity false g u
          let (up, un) := prev u j
          (gp && up) || (gn && un),
       (List.finRange (n + k)).any fun u =>
          let (gp, gn) := formulaPolarity false g u
          let (up, un) := prev u j
          (gp && un) || (gn && up))

/-- §E.7.2: syntactic polarity of `C`'s output with respect to input `j`. -/
def circuitPolarity {n : Nat} (C : BooleanCircuit n) (j : Fin n) : Bool × Bool :=
  circuitPrefixPolarity C C.gateCount le_rfl C.output j

/-- §E.7.2: conservative syntactic polarity graph of `F` (always sound, computed in `P`). -/
def syntacticSigns (F : RawSystem) : Signs F.q where
  positive i j := (circuitPolarity (F.verify i) (j.castAdd F.witnessBits)).1
  negative i j := (circuitPolarity (F.verify i) (j.castAdd F.witnessBits)).2

/-- §E.7.2: raw bitstring function outputting `encodeSigns (syntacticSigns F)` (`[]` if invalid). -/
def syntacticGraphBits (bits : List Bool) : List Bool :=
  match RawSystem.decode bits with
  | none => []
  | some F => encodeSigns (syntacticSigns F)

/-- §E.7.2: explicit witness transformer circuit tuple for node `i`, mapping
`(p, q', α, β, w)` to a target witness `w' : Transcript witnessBits`. -/
abbrev transformerArity (i witnessBits : Nat) : Nat :=
  i + (i + (i * witnessBits + (i * witnessBits + witnessBits)))

structure WitnessTransformer (q witnessBits : Nat) (i : Fin q) where
  bit : Fin witnessBits → BooleanCircuit (transformerArity i.val witnessBits)

namespace WitnessTransformer

def packInput {i witnessBits : Nat} (p q' : Fin i → Bool)
    (α β : Fin i → Transcript witnessBits) (w : Transcript witnessBits) :
    Transcript (transformerArity i witnessBits) :=
  let flat (t : Fin i → Transcript witnessBits) : Transcript (i * witnessBits) :=
    fun s => t (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
  Fin.append p (Fin.append q' (Fin.append (flat α) (Fin.append (flat β) w)))

def eval {q witnessBits : Nat} {i : Fin q} (T : WitnessTransformer q witnessBits i)
    (p q' : History i) (α β : Fin i.val → Transcript witnessBits)
    (w : Transcript witnessBits) : Transcript witnessBits :=
  fun b => (T.bit b).eval (packInput p q' α β w)

def prefixCertified (F : RawSystem) (i : Fin F.q) (p : History i)
    (α : Fin i.val → Transcript F.witnessBits) : Prop :=
  ∀ j : Fin i.val, p j = true →
    (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
      (Fin.append (fun k : Fin j.val => p ⟨k.val, k.isLt.trans j.isLt⟩) (α j)) = true

/-- Soundness of `T`: every certified pair `p ≼_i^G q'` and source witness `w`
is mapped to a valid target witness for `V_i(q', ·)`. -/
def Sound (F : RawSystem) (G : Signs F.q) (i : Fin F.q)
    (T : WitnessTransformer F.q F.witnessBits i) : Prop :=
  ∀ (p q' : History i) (α β : Fin i.val → Transcript F.witnessBits)
    (w : Transcript F.witnessBits),
    prefixCertified F i p α → prefixCertified F i q' β →
    LocalLE G.graph i p q' →
    (F.verify i).eval (Fin.append p w) = true →
    (F.verify i).eval (Fin.append q' (T.eval p q' α β w)) = true

def encode {q witnessBits : Nat} {i : Fin q} (T : WitnessTransformer q witnessBits i) : List Bool :=
  frameWords (List.ofFn fun b => encodeCircuit (T.bit b))

def decodeBits (arity : Nat) : (k : Nat) → List (List Bool) → Option (Fin k → BooleanCircuit arity)
  | 0, [] => some fun b => b.elim0
  | k + 1, c :: cs => do
    let (hd, tail) ← readCircuit arity c
    if tail.isEmpty then
      let tl ← decodeBits arity k cs
      pure (Fin.cons hd tl)
    else none
  | _, _ => none

def decode (q witnessBits : Nat) (i : Fin q) (bits : List Bool) :
    Option (WitnessTransformer q witnessBits i) := do
  let ws ← readFrameWords bits
  let cs ← decodeBits (transformerArity i.val witnessBits) witnessBits ws
  pure ⟨cs⟩

end WitnessTransformer

/-- §E.7.2: encoding of `(F, G, i, T)` for witness-transformer verification. -/
def encodeTransformerQuery (F : RawSystem) (G : Signs F.q) (i : Fin F.q)
    (T : WitnessTransformer F.q F.witnessBits i) : List Bool :=
  frame (encodeGraphInstance F G) (unary i.val ++ T.encode)

def decodeTransformerQuery (bits : List Bool) :
    Option (Σ F : RawSystem, Σ _G : Signs F.q, Σ i : Fin F.q, WitnessTransformer F.q F.witnessBits i) := do
  let (len, r0) ← readUnary bits
  if len ≤ r0.length then
    let ⟨F, G⟩ ← decodeGraphInstance (r0.take len)
    let (i, tBits) ← readUnary (r0.drop len)
    if hi : i < F.q then
      let T ← WitnessTransformer.decode F.q F.witnessBits ⟨i, hi⟩ tBits
      some ⟨F, G, ⟨i, hi⟩, T⟩
    else none
  else none

/-- §E.7.2: language of valid witness-transformer certificates (in `coNP`). -/
def WitnessTransformerValid (bits : List Bool) : Prop :=
  ∃ q, decodeTransformerQuery bits = some q ∧
    q.2.2.2.Sound q.1 q.2.1 q.2.2.1

/-- §E.7.2: the manuscript's example `V(a, w) = [w = a]`. -/
def syntacticExampleRaw : RawSystem where
  q := 2
  witnessBits := 1
  verify i :=
    match i with
    | ⟨0, _⟩ => BooleanCircuit.constant 1 true
    | ⟨1, _⟩ => BooleanCircuit.ofFormula (.agree (.input ⟨1, by omega⟩) (.input ⟨0, by omega⟩))

/-- Witness transformer `T(p, q', α, β, w) = q'_0` (equivalently `w ⊕ p_0 ⊕ q'_0`)
certifying that both syntactic signs into node `1` can be dropped. -/
def syntacticExampleTransformer : WitnessTransformer 2 1 ⟨1, by omega⟩ where
  bit _ := BooleanCircuit.projection (1 : Fin 5)

/-- E3: soundness + polynomial-factor approximation for `globalRank` (`A`) or
`canonicalWeight` (`W`) on a decoded graph output bitstring `gBits`. -/
def SoundApproxOutput (F : RawSystem) (approx : Polynomial Nat) (useRank : Bool)
    (gBits : List Bool) : Prop :=
  gBits.length = 2 * (F.q * F.q) ∧
  let G := readSigns F.q gBits
  Respects G.graph F.system ∧
  if useRank then
    globalRank G.graph RawSystem.lastBit ≤
      approx.eval F.encode.length * globalRank (minSignGraph F.system) RawSystem.lastBit
  else
    canonicalWeight G.graph ≤
      approx.eval F.encode.length * canonicalWeight (minSignGraph F.system)

end NPOracle.SemanticGraph
