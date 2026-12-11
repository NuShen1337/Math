import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Nat.Log
import Theoretical.Hierarchy.Field.LocalArithmetizationModel
import Theoretical.Hierarchy.Field.CoordinateSumCheckModel
import Theoretical.Hierarchy.Advice.RawParityAffineModel
import Theoretical.Witness.RandomCutClockModel
import Theoretical.Witness.MultiRoundSimModel
import Theoretical.Machines.BitOracle.BitOracleTimeModel
import Theoretical.Machines.BitOracle.BitQuerySubstitutionModel
import Theoretical.Machines.BitOracle.BitWriterModel
import Theoretical.Machines.BitOracle.BitWriterIndexModel
import Theoretical.Hierarchy.Field.ResidueUniformQueryModel
import Theoretical.Hierarchy.FixedMod.FixedModUniformModel

open scoped BigOperators Polynomial

namespace NPOracle.FixedModField

open BitEmit BitOracleTime RawSATBatch SATQueryCertificate LocalArithmetization
  RawParityWitnessVerifierTM AdaptiveSATBlocks RandomCutSampling FairSampling

/-! ### Finite field `𝔽_{p^h}` coefficient vectors over `ZMod p` -/

def dBits (p : Nat) : Nat := Nat.clog 2 p

abbrev Coeffs (p h : Nat) := Fin h → ZMod p

def zeroCoeffs (p h : Nat) : Coeffs p h := fun _ => 0

def scalarCoeffs (p h c : Nat) : Coeffs p h := fun i => if i.val = 0 then (c : ZMod p) else 0

def oneCoeffs (p h : Nat) : Coeffs p h := scalarCoeffs p h 1

def bitCoeffs (p h : Nat) (b : Bool) : Coeffs p h := if b then oneCoeffs p h else zeroCoeffs p h

def equalCoeffs {p h : Nat} (a b : Coeffs p h) : Bool :=
  (List.ofFn fun i : Fin h => decide (a i = b i)).all id

def encodeDigit (p : Nat) (z : ZMod p) : List Bool :=
  List.ofFn (binaryTranscript (dBits p) z.val)

def encodeCoeffs (p : Nat) {h : Nat} (v : Coeffs p h) : List Bool :=
  (List.finRange h).flatMap fun i => encodeDigit p (v i)

def decodeDigit (p : Nat) (bs : Transcript (dBits p)) : ZMod p :=
  (binaryValue bs : ZMod p)

def decodeCoeffs (p h : Nat) (bs : Transcript (h * dBits p)) : Coeffs p h :=
  fun i => decodeDigit p (readTable bs i)

/-- Base-`p` decoding from `Nat` into `Fin h → ZMod p` (bijective on `Fin (p ^ h)`). -/
def indexToCoeffs (p h k : Nat) : Coeffs p h :=
  fun i => ((k / p ^ i.val) % p : ZMod p)

def coeffsToIndex (p : Nat) {h : Nat} (v : Coeffs p h) : Nat :=
  ∑ i : Fin h, (v i).val * p ^ i.val

noncomputable def polyOfVec (p : Nat) : (h : Nat) → Coeffs p h → (ZMod p)[X]
  | 0, _ => 0
  | h + 1, v => Polynomial.C (v 0) + Polynomial.X * polyOfVec p h (fun i => v i.succ)

noncomputable def monicCand (p h : Nat) (v : Coeffs p h) : (ZMod p)[X] :=
  Polynomial.X ^ h + polyOfVec p h v

abbrev Residue (p : Nat) {h : Nat} (m : Coeffs p h) := AdjoinRoot (monicCand p h m)

noncomputable def quotVal (p : Nat) {h : Nat} (m v : Coeffs p h) : Residue p m :=
  AdjoinRoot.mk (monicCand p h m) (polyOfVec p h v)

/-! ### Executable monic irreducible search over `ZMod p` -/

def encodedCoeff {p h : Nat} (v : Coeffs p h) (k : Nat) : ZMod p :=
  if hk : k < h then v ⟨k, hk⟩ else if k = h then 1 else 0

def convCoeff {p n m : Nat} (a : Coeffs p n) (b : Coeffs p m) (k : Nat) : ZMod p :=
  ∑ i : Fin (k + 1), encodedCoeff a i.val * encodedCoeff b (k - i.val)

def matchesProd {p n m l : Nat} (v : Coeffs p n) (a : Coeffs p m) (b : Coeffs p l) : Bool :=
  decide (∀ k : Fin (n + 1), convCoeff a b k.val = encodedCoeff v k.val)

def passesFactor (p : Nat) {h : Nat} (v : Coeffs p h) : Bool :=
  decide (∀ i : Fin (h - 1),
    ∀ ka : Fin (p ^ (i.val + 1)), ∀ kb : Fin (p ^ (h - (i.val + 1))),
      !(matchesProd v (indexToCoeffs p (i.val + 1) ka.val)
        (indexToCoeffs p (h - (i.val + 1)) kb.val)))

def findModulusIdx (p h : Nat) : Option (Fin (p ^ h)) :=
  (List.finRange (p ^ h)).find? fun k => passesFactor p (indexToCoeffs p h k.val)

def findModulus (p h : Nat) : Coeffs p h :=
  indexToCoeffs p h ((findModulusIdx p h).map Fin.val |>.getD 0)

def fieldWidth (p target : Nat) : Nat := max 1 (Nat.clog p (target + 1))

def selectNodes (p h d : Nat) : Fin (d + 1) → Coeffs p h :=
  fun i => indexToCoeffs p h (i.val + 1)

/-! ### Executable field arithmetic, interpolation, and circuit trace evaluation -/

def add {p h : Nat} (a b : Coeffs p h) : Coeffs p h := fun i => a i + b i

def sub {p h : Nat} (a b : Coeffs p h) : Coeffs p h := fun i => a i - b i

def lowerCoeff {p h : Nat} (v : Coeffs p h) (i : Nat) : ZMod p :=
  if hi : i < h then v ⟨i, hi⟩ else 0

def prodCoeff {p h : Nat} (a b : Coeffs p h) (k : Nat) : ZMod p :=
  ∑ i : Fin (k + 1), lowerCoeff a i.val * lowerCoeff b (k - i.val)

def cancelCoeff {p h : Nat} (m : Coeffs p h) (shift : Nat) (cs : Nat → ZMod p) : Nat → ZMod p :=
  let lead := cs (h + shift)
  fun i => cs i - lead * (if shift ≤ i then encodedCoeff m (i - shift) else 0)

def reduceCoeffs {p h : Nat} (m : Coeffs p h) : Nat → (Nat → ZMod p) → Nat → ZMod p
  | 0, cs => cs
  | shift + 1, cs => reduceCoeffs m shift (cancelCoeff m shift cs)

def mul {p h : Nat} (m a b : Coeffs p h) : Coeffs p h :=
  let red := reduceCoeffs m h (prodCoeff a b)
  fun i => red i.val

def mulEqOne {p h : Nat} (m a b : Coeffs p h) : Bool :=
  equalCoeffs (mul m a b) (oneCoeffs p h)

def findInvIdx (p : Nat) {h : Nat} (m a : Coeffs p h) : Option (Fin (p ^ h)) :=
  (List.finRange (p ^ h)).find? fun k => mulEqOne m a (indexToCoeffs p h k.val)

def inv (p : Nat) {h : Nat} (m a : Coeffs p h) : Coeffs p h :=
  match findInvIdx p m a with
  | some k => indexToCoeffs p h k.val
  | none => zeroCoeffs p h

def sumCodes (p h : Nat) (xs : List (Coeffs p h)) : Coeffs p h :=
  xs.foldr add (zeroCoeffs p h)

def prodCodes (p h : Nat) (m : Coeffs p h) (xs : List (Coeffs p h)) : Coeffs p h :=
  xs.foldr (mul m) (oneCoeffs p h)

def interpVal (p : Nat) {h d : Nat} (m : Coeffs p h)
    (nodes samples : Fin (d + 1) → Coeffs p h) (pt : Coeffs p h) : Coeffs p h :=
  sumCodes p h (List.ofFn fun i =>
    mul m (samples i) (prodCodes p h m (List.ofFn fun j =>
      if j = i then oneCoeffs p h
      else mul m (inv p m (sub (nodes i) (nodes j))) (sub pt (nodes j)))))

def sumBoolCodes (p h : Nat) : (k : Nat) → ((Fin k → Bool) → Coeffs p h) → Coeffs p h
  | 0, term => term Fin.elim0
  | k + 1, term => add
      (sumBoolCodes p h k (fun v => term (Fin.cons false v)))
      (sumBoolCodes p h k (fun v => term (Fin.cons true v)))

def localValCode {p h k : Nat} (m : Coeffs p h) (valid : (Fin k → Bool) → Bool)
    (args : Fin k → Coeffs p h) : Coeffs p h :=
  sumBoolCodes p h k fun assign =>
    if valid assign then
      prodCodes p h m (List.ofFn fun i =>
        if assign i then args i else sub (oneCoeffs p h) (args i))
    else zeroCoeffs p h

def gateValCode {p h : Nat} (m : Coeffs p h) (c : Constraint) (xs : List (Coeffs p h)) :
    Coeffs p h :=
  localValCode m c.valid (fun j => xs[c.wire j]?.getD (zeroCoeffs p h))

def traceCode {p h : Nat} (m : Coeffs p h) (cs : List Constraint) (xs : List (Coeffs p h)) :
    Coeffs p h :=
  prodCodes p h m (cs.map (gateValCode m · xs))

def affinePoint {p h n : Nat} (m : Coeffs p h) (x : Transcript n) (t : Coeffs p h)
    (dir : Fin n → Coeffs p h) : Fin n → Coeffs p h :=
  fun i => add (bitCoeffs p h (x i)) (mul m t (dir i))

/-! ### Sum-check transcript verification over `𝔽_{p^h}` -/

structure Edge (p h : Nat) where
  incoming : Coeffs p h
  outgoing : Coeffs p h

def advanceEdge {p h : Nat} (st : Bool × Coeffs p h) (e : Edge p h) : Bool × Coeffs p h :=
  (st.1 && equalCoeffs e.incoming st.2, e.outgoing)

def checkEdges {p h : Nat} (es : List (Edge p h)) (claim last : Coeffs p h) : Bool :=
  let st := es.foldl advanceEdge (true, claim)
  st.1 && equalCoeffs st.2 last

def mkEdge (p : Nat) {h d : Nat} (m : Coeffs p h)
    (nodes values : Fin (d + 1) → Coeffs p h) (pt : Coeffs p h) : Edge p h :=
  let ev := interpVal p m nodes values
  ⟨add (ev (zeroCoeffs p h)) (ev (oneCoeffs p h)), ev pt⟩

def verifySumCheck (p : Nat) {h r : Nat} (m : Coeffs p h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coeffs p h)
    (hist : List (Coeffs p h)) (tape : Fin r → Coeffs p h)
    (samples : Fin r → Fin (degreeBound cs + 1) → Coeffs p h) (claim : Coeffs p h) : Bool :=
  let es := List.ofFn fun i : Fin r => mkEdge p m nodes (samples i) (tape i)
  checkEdges es claim (traceCode m cs (hist ++ List.ofFn tape))

/-! ### Bounded rejection sampling of `Fin (p ^ h)` from fair coins -/

def sampleBits (p h : Nat) : Nat := Nat.clog 2 (p ^ h)

def sampleTries (r : Nat) : Nat := r + 4

def sampleAttempt (p h t : Nat) (coins : Transcript (t * sampleBits p h)) : Option (Fin (p ^ h)) :=
  if hfit : p ^ h ≤ 2 ^ sampleBits p h then
    let e := binaryBlock (d := p ^ h) (r := 2 ^ sampleBits p h - p ^ h) (Nat.add_sub_of_le hfit)
    attempt e t coins
  else none

def sampleIndex (p h t : Nat) (coins : Transcript (t * sampleBits p h)) : Nat :=
  (sampleAttempt p h t coins).map Fin.val |>.getD 0

def sampleVec (p h r t : Nat) (coins : Transcript (r * (t * sampleBits p h))) :
    Fin r → Coeffs p h :=
  fun i => indexToCoeffs p h (sampleIndex p h t (readTable coins i))

def sampleVecOk (p h r t : Nat) (coins : Transcript (r * (t * sampleBits p h))) : Bool :=
  (List.ofFn fun i : Fin r => (sampleAttempt p h t (readTable coins i)).isSome).all id

/-! ### Field parameter schedules for `parityConstraints n` -/

abbrev modDegree (n : Nat) : Nat := degreeBound (parityConstraints n)

def lineWidth (p n : Nat) : Nat := fieldWidth p (modDegree n + 2)

def lineModulus (p n : Nat) : Coeffs p (lineWidth p n) := findModulus p (lineWidth p n)

def checkTarget (n : Nat) : Nat := 16 * parityTailWidth n * modDegree n + modDegree n + 2

def checkWidth (p n : Nat) : Nat := fieldWidth p (checkTarget n)

def checkModulus (p n : Nat) : Coeffs p (checkWidth p n) := findModulus p (checkWidth p n)

/-! ### Public interfaces for uniform program checking and random self-reduction -/

/-- A uniform polynomial-time Blum–Kannan program checker for `L`: a single
clocked randomized oracle Turing machine outputting `[O w]` (accepting `O w`)
or `[]` (detecting a bug), with completeness `≥ 2/3` when `O = characteristic L`
and soundness `Pr[output = [!characteristic L w]] ≤ 1/3` for every oracle `O`. -/
def UniformCheckable (L : List Bool → Prop) : Prop :=
  ∃ (M : Machine) (coins time : Polynomial Nat),
    ∀ (O : List Bool → Bool) (w : List Bool),
      ∃ out : Transcript (coins.eval w.length) → Option Bool,
        (∀ t, BitQuerySubstitution.Returns M O (beforeInput w t) (out t).toList (time.eval w.length)) ∧
        (∀ t, out t = none ∨ out t = some (O w)) ∧
        (O = characteristic L →
          3 * eventCount (Transcript (coins.eval w.length))
            (fun t => out t ≠ some (characteristic L w)) ≤
            Fintype.card (Transcript (coins.eval w.length))) ∧
        3 * eventCount (Transcript (coins.eval w.length))
          (fun t => out t = some (!characteristic L w)) ≤
          Fintype.card (Transcript (coins.eval w.length))

/-- A uniform `BitEmit`-clocked non-adaptive (one-batch) program checker with
perfect completeness and soundness error at most `1/2`, matching the repo's
`UniformParityCheck` interface. -/
structure OneBatchChecker (L : List Bool → Prop) where
  coins : Nat → Nat
  slots : Nat → Nat
  cap : Polynomial Nat
  query : (w : List Bool) → Transcript (coins w.length) → Fin (slots w.length) → List Bool
  post : (w : List Bool) → Transcript (coins w.length) → Bool → Transcript (slots w.length) → Bool
  coinsClock : Counts (id : List Bool → List Bool) (fun w => coins w.length)
  slotsClock : Counts (id : List Bool → List Bool) (fun w => slots w.length)
  queryClock : Writes
    (rowInput (fun a : Σ w : List Bool, Transcript (coins w.length) => frame a.1 (List.ofFn a.2))
      (fun a => slots a.1.length))
    (fun z => query z.1.1 z.1.2 z.2)
  postClock : Tests
    (fun a : Σ w : List Bool, Transcript (coins w.length) × Bool × Transcript (slots w.length) =>
      frame (frame a.1 (List.ofFn a.2.1)) (a.2.2.1 :: List.ofFn a.2.2.2))
    (fun a => post a.1 a.2.1 a.2.2.1 a.2.2.2)
  wordBound : ∀ w : List Bool, w.length ≤ cap.eval w.length
  queryBound : ∀ (w : List Bool) (t : Transcript (coins w.length)) (i : Fin (slots w.length)),
    (query w t i).length ≤ cap.eval w.length
  complete : ∀ w t,
    post w t (characteristic L w) (fun i => characteristic L (query w t i)) = true
  sound : ∀ (O : List Bool → Bool) (w : List Bool),
    O w ≠ characteristic L w →
    4 * eventCount (Transcript (coins w.length))
      (fun t => post w t (O w) (fun i => O (query w t i)) = true) ≤
      Fintype.card (Transcript (coins w.length))

/-- A uniform `BitEmit`-clocked non-adaptive random self-reduction for `L` with
strictly input-independent per-slot query marginals and error `< 1/10`. -/
structure NonAdaptiveSelfReducible (L : List Bool → Prop) where
  coins : Nat → Nat
  slots : Nat → Nat
  query : (n : Nat) → Transcript n → Transcript (coins n) → Fin (slots n) → List Bool
  output : (n : Nat) → Transcript (coins n) → Transcript (slots n) → Bool
  coinsClock : Counts (id : List Bool → List Bool) (fun w => coins w.length)
  slotsClock : Counts (id : List Bool → List Bool) (fun w => slots w.length)
  queryClock : Writes
    (rowInput (fun a : Σ w : List Bool, Transcript (coins w.length) => frame a.1 (List.ofFn a.2))
      (fun a => slots a.1.length))
    (fun z => query z.1.1.length z.1.1.get z.1.2 z.2)
  outputClock : Tests
    (fun a : Σ w : List Bool, Transcript (coins w.length) × Transcript (slots w.length) =>
      frame (frame a.1 (List.ofFn a.2.1)) (List.ofFn a.2.2))
    (fun a => output a.1.length a.2.1 a.2.2)
  marginal : ∀ (n : Nat) (x y : Transcript n) (j : Fin (slots n)) (q : List Bool),
    eventCount (Transcript (coins n)) (fun t => query n x t j = q) =
      eventCount (Transcript (coins n)) (fun t => query n y t j = q)
  correct : ∀ (w : List Bool),
    10 * eventCount (Transcript (coins w.length))
      (fun t => output w.length t (fun j => characteristic L (query w.length w.get t j)) ≠
        characteristic L w) ≤
      Fintype.card (Transcript (coins w.length))

end NPOracle.FixedModField
