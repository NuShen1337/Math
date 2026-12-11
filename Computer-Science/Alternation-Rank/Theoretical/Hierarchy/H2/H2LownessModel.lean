import Theoretical.Hierarchy.Advice.AdviceTableModel
import Theoretical.Hierarchy.Advice.ShiftBatchModel
import Theoretical.Hierarchy.Toda.TodaSecondLevelModel
import Theoretical.Machines.BitOracle.BitEmitModel
import Theoretical.Machines.BitOracle.BitOracleReplayModel
import Theoretical.Hierarchy.Advice.UniformParityBlocksModel
import Theoretical.Hierarchy.Advice.RawParityCircuitCheckerModel

namespace NPOracle.H2Lowness

open Polynomial BitOracleTime BitQuerySubstitution BitOracleReplay BitEmit
  SATQueryCertificate RawSATBatch AdaptiveSATBlocks OracleDecision
  TodaExistential.Timed BinaryResidue ThresholdEncoding

/-- `NP/poly ∩ coNP/poly` restricted to single-valued verifiers (`NPSV/poly`):
every candidate advice table is free of conflicting certificates, even when it
is not the honest row. Undefined (empty) entries on bad rows are allowed. -/
def InNPSVPoly (O : List Bool → Prop) : Prop :=
  ∃ P : AdviceTable, P.Correct O ∧ ∀ m a, NoConflictingAnswers (P.check m a)

/-- `NPMV_t/poly`: every candidate advice table provides a certificate for at
least one bit on every in-range input. Conflicting certificates on bad rows are
allowed. -/
def InNPMVtPoly (O : List Bool → Prop) : Prop :=
  ∃ P : AdviceTable, P.Correct O ∧
    ∀ m a (w : List Bool), w.length ≤ m → ∃ b y, P.check m a w b y = true

/-- Acceptance event of a 2-message public-coin Arthur–Merlin verifier `V` on
input `w` and Arthur coin string `r`. -/
def amAccepts (V : Generator) (c p : Polynomial Nat) (w : List Bool)
    (r : Transcript (c.eval w.length)) : Prop :=
  ∃ y : Transcript (p.eval w.length),
    V.generate (frame (beforeInput w r) (List.ofFn y)) = [true]

/-- Uniform clocked `AM` with two-sided error at most `1/3`. -/
def InAM (L : List Bool → Prop) : Prop :=
  ∃ (V : Generator) (c p : Polynomial Nat), ∀ w : List Bool,
    (L w → 3 * eventCount (Transcript (c.eval w.length)) (fun r => ¬ amAccepts V c p w r) ≤
      Fintype.card (Transcript (c.eval w.length))) ∧
    (¬ L w → 3 * eventCount (Transcript (c.eval w.length)) (amAccepts V c p w) ≤
      Fintype.card (Transcript (c.eval w.length)))

def InAMInterCoAM (L : List Bool → Prop) : Prop :=
  InAM L ∧ InAM (fun w => ¬ L w)

/-- Uniform clocked `AM` with perfect completeness (`= 1`) and soundness error
at most `1/4`. -/
def InAMPerfect (L : List Bool → Prop) : Prop :=
  ∃ (V : Generator) (c p : Polynomial Nat), ∀ w : List Bool,
    (L w → ∀ r : Transcript (c.eval w.length), amAccepts V c p w r) ∧
    (¬ L w → 4 * eventCount (Transcript (c.eval w.length)) (amAccepts V c p w) ≤
      Fintype.card (Transcript (c.eval w.length)))

def InAMInterCoAMPerfect (L : List Bool → Prop) : Prop :=
  InAMPerfect L ∧ InAMPerfect (fun w => ¬ L w)

/-- Parameterized acceptance event of an `AM / O(log n)` verifier receiving a
length-dependent scalar advice index encoded in unary. -/
def amAdviceAccepts (V : Generator) (c p : Polynomial Nat) (w : List Bool) (tag : Nat)
    (r : Transcript (c.eval w.length)) : Prop :=
  ∃ y : Transcript (p.eval w.length),
    V.generate (frame w (frame (unary tag) (frame (List.ofFn r) (List.ofFn y)))) = [true]

/-- `AM / O(log n)`: a length-dependent advice value in `Fin (B.eval n)` for a
polynomial `B` (at most `⌈log₂ B(n)⌉` bits), supplied in unary to a clocked
public-coin Arthur–Merlin verifier with error at most `1/3`. -/
def InAMLogAdvice (L : List Bool → Prop) : Prop :=
  ∃ (B c p : Polynomial Nat) (V : Generator) (adv : ∀ n, Fin (B.eval n)),
    ∀ w : List Bool,
      (L w → 3 * eventCount (Transcript (c.eval w.length))
        (fun r => ¬ amAdviceAccepts V c p w (adv w.length).val r) ≤
          Fintype.card (Transcript (c.eval w.length))) ∧
      (¬ L w → 3 * eventCount (Transcript (c.eval w.length))
        (amAdviceAccepts V c p w (adv w.length).val) ≤
          Fintype.card (Transcript (c.eval w.length)))

def InAMInterCoAMLogAdvice (L : List Bool → Prop) : Prop :=
  InAMLogAdvice L ∧ InAMLogAdvice (fun w => ¬ L w)

/-- Relativized `Σ₂^{p, O}`: two polynomial-length quantifier blocks `∃ u ∀ v`
checked by a polynomially clocked adaptive `O`-oracle machine. -/
def InSigmaTwoOracle (O L : List Bool → Prop) : Prop :=
  ∃ (M : Machine) (p q time : Polynomial Nat), ∀ w : List Bool,
    (∀ (u : Transcript (p.eval w.length)) (v : Transcript (q.eval w.length)),
      ∃ b : Bool, Returns M (characteristic O)
        (beforeInput (beforeInput w u) v) [b] (time.eval w.length)) ∧
    (L w ↔ ∃ u : Transcript (p.eval w.length), ∀ v : Transcript (q.eval w.length),
      Returns M (characteristic O)
        (beforeInput (beforeInput w u) v) [true] (time.eval w.length))

def LowForSigmaTwo (O : List Bool → Prop) : Prop :=
  ∀ L : List Bool → Prop, InSigmaTwoOracle O L → InSigmaTwo L

/-- `Σ₂^p / O(log n)`: scalar advice in `Fin (B.eval n)` encoded in unary and
fed to a uniform `Σ₂^p` language. -/
def InSigmaTwoLogAdvice (L : List Bool → Prop) : Prop :=
  ∃ (B : Polynomial Nat) (K : List Bool → Prop) (adv : ∀ n, Fin (B.eval n)),
    InSigmaTwo K ∧ ∀ w : List Bool, L w ↔ K (frame w (unary (adv w.length).val))

/-- `Θ₃^p = P^{Σ₂^p}_∥`: deterministic polynomial time making one non-adaptive
parallel batch of queries to a `Σ₂^p` oracle. -/
def InThetaThree (L : List Bool → Prop) : Prop :=
  ∃ O, InSigmaTwo O ∧ ∃ A : PolynomialSATBatchDecision,
    (∀ n, A.coins.eval n = 0) ∧
    ∀ w t, A.output (characteristic O) w t = characteristic L w

/-- A non-adaptive public-coin program checker: queries `w` directly for the
initial claim, issues `slots |w|` additional queries determined by `(w, r)`,
and runs `post` to accept or flag a bug. -/
structure PublicChecker where
  coins : Nat → Nat
  slots : Nat → Nat
  ask : (w : List Bool) → Transcript (coins w.length) → Fin (slots w.length) → List Bool
  post : (w : List Bool) → Transcript (coins w.length) → Bool → Transcript (slots w.length) → Bool

namespace PublicChecker

variable (C : PublicChecker)

abbrev Seed := Σ w : List Bool, Transcript (C.coins w.length)
abbrev Reply := Σ a : C.Seed, Bool × Transcript (C.slots a.1.length)

def seedWord (a : C.Seed) : List Bool := frame a.1 (List.ofFn a.2)
def replyWord (a : C.Reply) : List Bool := frame (C.seedWord a.1) (a.2.1 :: List.ofFn a.2.2)
def count (a : C.Seed) : Nat := C.slots a.1.length

def Clocked : Prop :=
  Counts (id : List Bool → List Bool) (fun w => C.coins w.length) ∧
  Counts (id : List Bool → List Bool) (fun w => C.slots w.length) ∧
  Writes (rowInput C.seedWord C.count) (fun z => C.ask z.1.1 z.1.2 z.2) ∧
  Tests C.replyWord (fun z => C.post z.1.1 z.1.2 z.2.1 z.2.2)

def run (w : List Bool) (A : List Bool → Bool) (r : Transcript (C.coins w.length)) : Bool :=
  C.post w r (A w) (fun j => A (C.ask w r j))

def Checks (O : List Bool → Prop) : Prop :=
  (∀ w : List Bool,
    3 * eventCount (Transcript (C.coins w.length)) (fun r => C.run w (characteristic O) r = false) ≤
      Fintype.card (Transcript (C.coins w.length))) ∧
  (∀ (A : List Bool → Bool) (w : List Bool), A w ≠ characteristic O w →
    3 * eventCount (Transcript (C.coins w.length)) (fun r => C.run w A r = true) ≤
      Fintype.card (Transcript (C.coins w.length)))

end PublicChecker

def PublicCheckable (O : List Bool → Prop) : Prop :=
  ∃ C : PublicChecker, C.Clocked ∧ C.Checks O

/-- Blum–Kannan uniform checkability by a polynomially clocked adaptive
randomized oracle machine outputting `[b]` for answer `b` or `[]` for `BUG`. -/
def UniformCheckable (O : List Bool → Prop) : Prop :=
  ∃ (M : Machine) (coins time : Polynomial Nat),
    (∀ (A : List Bool → Bool) (w : List Bool) (r : Transcript (coins.eval w.length)),
      ∃ out : Option Bool, Returns M A (beforeInput w r) out.toList (time.eval w.length)) ∧
    (∀ w : List Bool,
      3 * eventCount (Transcript (coins.eval w.length)) (fun r =>
        ¬ Returns M (characteristic O) (beforeInput w r) [characteristic O w]
          (time.eval w.length)) ≤
        Fintype.card (Transcript (coins.eval w.length))) ∧
    (∀ (A : List Bool → Bool) (w : List Bool),
      3 * eventCount (Transcript (coins.eval w.length)) (fun r =>
        Returns M A (beforeInput w r) [!characteristic O w] (time.eval w.length)) ≤
        Fintype.card (Transcript (coins.eval w.length)))

/-- Word-decreasing (length-nonincreasing, rank-decreasing) polynomial-time
self-reducibility (Balcázar 1990; Arvind–Köbler 2002, Definition 4 / Theorem 16). -/
def SelfReducible (O : List Bool → Prop) : Prop :=
  ∃ (M : Machine) (time : Polynomial Nat) (rank : List Bool → Nat),
    ∀ w : List Bool, ∃ qs,
      TracedReturns M (characteristic O) w [characteristic O w] (time.eval w.length) qs ∧
      ∀ q ∈ qs, q.length ≤ w.length ∧ rank q < rank w

/-- Check that every oracle query emitted along a `T`-tick replay of `M` on
`input` under claimed reply transcript `ans` carries an accepted certificate in
`P.check m a`. -/
def traceCertified (M : Machine) (P : AdviceTable) (m : Nat) (a : P.RowsAt m)
    (T : Nat) (input : List Bool) (ans : Transcript T)
    (proofs : Transcript (T * P.proofSize.eval m)) : Bool :=
  (List.ofFn fun j : Fin T =>
    let cfg := replay M input ((List.ofFn ans).take j.val)
    !(M.queryAt cfg).isSome || P.check m a (query M cfg) (ans j) (readTable proofs j)).all id

/-- Safe advice string in Arvind–Köbler (JCSS 2002, p. 18): no input has
accepted certificates for both `0` and `1`. Empty/undefined entries are allowed. -/
def SafeAdvice (P : AdviceTable) (m : Nat) (a : P.RowsAt m) : Prop :=
  NoConflictingAnswers (P.check m a)

/-- Intended `∃ z` soundness formulation of the Claim on p. 18 of Arvind–Köbler
(JCSS 2002, Theorem 23; preprint p. 18): quantifies over ALL safe advice tables
`a : P.RowsAt m`, asserting perfect completeness (`= 1`) and soundness error
`≤ 1/4` uniformly for every safe `a`. -/
def AK02Page18Claim (P : AdviceTable) (A : List Bool → Prop) : Prop :=
  ∃ (B C : Generator) (zLen rLen : Polynomial Nat), ∀ (m : Nat) (y : List Bool),
    y.length ≤ m → ∀ (a : P.RowsAt m), SafeAdvice P m a →
      (A y →
        (∀ r : Transcript (rLen.eval m), ∃ z : Transcript (zLen.eval m),
          B.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) ∧
        4 * eventCount (Transcript (rLen.eval m)) (fun r => ∃ z : Transcript (zLen.eval m),
          C.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) ≤
          Fintype.card (Transcript (rLen.eval m))) ∧
      (¬ A y →
        (∀ r : Transcript (rLen.eval m), ∃ z : Transcript (zLen.eval m),
          C.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) ∧
        4 * eventCount (Transcript (rLen.eval m)) (fun r => ∃ z : Transcript (zLen.eval m),
          B.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) ≤
          Fintype.card (Transcript (rLen.eval m)))

/-- Literal `∀ z` soundness wording appearing in the p. 18 Claim of
Arvind–Köbler (JCSS 2002), where the soundness quantifier `∀ z` is a typo for
`∃ z`. As formalized in `ak02_claim_literal_trivial`, this literal wording holds
vacuously for every `P` and every `A`. -/
def AK02Page18ClaimLiteral (P : AdviceTable) (A : List Bool → Prop) : Prop :=
  ∃ (B C : Generator) (zLen rLen : Polynomial Nat), ∀ (m : Nat) (y : List Bool),
    y.length ≤ m → ∀ (a : P.RowsAt m), SafeAdvice P m a →
      (A y →
        (∀ r : Transcript (rLen.eval m), ∃ z : Transcript (zLen.eval m),
          B.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) ∧
        4 * eventCount (Transcript (rLen.eval m)) (fun r => ∀ z : Transcript (zLen.eval m),
          C.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) ≤
          Fintype.card (Transcript (rLen.eval m))) ∧
      (¬ A y →
        (∀ r : Transcript (rLen.eval m), ∃ z : Transcript (zLen.eval m),
          C.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) ∧
        4 * eventCount (Transcript (rLen.eval m)) (fun r => ∀ z : Transcript (zLen.eval m),
          B.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) ≤
          Fintype.card (Transcript (rLen.eval m)))

/-- Explicit external complexity hypothesis stating the claimed Arvind–Köbler
`NPMV/poly` lowness theorem (JCSS 2002, Theorem 23; cited as Theorem 22 in
CCC 2025 Theorem 11): every uniformly checkable language in
`NP/poly ∩ coNP/poly` is low for `Σ₂^p`. Passed explicitly rather than asserted
as an `axiom` (per manuscript §11.6) because the published p. 18 proof sketch
contains a gap for safe empty advice strings. -/
def ArvindKoblerNPMVLowness : Prop :=
  ∀ O : List Bool → Prop, UniformCheckable O → TwoSidedAdvice O → LowForSigmaTwo O

/-- Append `a` dummy `.literal false` gates and `b` dummy `.all Fin.elim0` gates
without altering any wire up to `C.output`. -/
def padCircuit {n : Nat} (C : BooleanCircuit n) (a b : Nat) : BooleanCircuit n where
  gateCount := C.gateCount + (a + b)
  gate i :=
    if h : i.val < C.gateCount then
      (C.gate ⟨i.val, h⟩).renameInputs (fun j => ⟨j.val, by have := j.isLt; omega⟩)
    else if i.val < C.gateCount + a then
      .literal false
    else
      .all Fin.elim0
  output := ⟨C.output.val, by have := C.output.isLt; omega⟩

/-- Pad any word `w` of length at most `m` to exact length `m + 15` while
preserving `wordCircuitParity`. -/
def padParity (m : Nat) (w : List Bool) : List Bool :=
  if w.length ≤ m then
    match readParityCircuit w with
    | none => List.replicate (m + 15) true
    | some q =>
      let d := m + 15 - w.length
      let b := d % 4
      let a := (d - 5 * b) / 4
      encodeParityCircuit ⟨q.1, padCircuit q.2 a b⟩
  else
    List.replicate (m + 15) true

section FGM

open scoped BigOperators

/-- Parameters for FGMSTZ perfect-completeness amplification of an `AM`
protocol with `c` Arthur coins and `p` Merlin bits. -/
def fgmK (c : Nat) : Nat := 2 * (c + 100)
def fgmD (c : Nat) : Nat := 2 * fgmK c * c
def fgmT (c : Nat) : Nat := fgmD c + 1
def fgmR (c : Nat) : Nat := fgmD c * fgmT c + 2
def fgmCoins (c : Nat) : Nat := fgmR c * fgmD c
def fgmProof (c p : Nat) : Nat := fgmT c * fgmD c + fgmR c * (fgmT c * (2 * fgmK c * p))

/-- Pointwise FGMSTZ verifier combining `2 * fgmK c` majority amplification,
`fgmT c` Lautemann shift vectors supplied by Merlin, and `fgmR c` parallel
challenges chosen by Arthur. -/
def fgmTest (c p : Nat) (f : Transcript c → Transcript p → Bool)
    (coins : Transcript (fgmCoins c)) (proof : Transcript (fgmProof c p)) : Bool :=
  let sp := readPair (m := fgmT c * fgmD c) (n := fgmR c * (fgmT c * (2 * fgmK c * p))) proof
  (List.ofFn fun i : Fin (fgmR c) =>
    let g := readTable (m := fgmR c) (n := fgmD c) coins i
    let wi := readTable (m := fgmR c) (n := fgmT c * (2 * fgmK c * p)) sp.2 i
    decide (∃ j : Fin (fgmT c),
      let s := readTable (m := fgmT c) (n := fgmD c) sp.1 j
      let wij := readTable (m := fgmT c) (n := 2 * fgmK c * p) wi j
      fgmK c < ∑ l : Fin (2 * fgmK c),
        let u : Transcript c := fun idx =>
          Bool.xor (readTable (m := 2 * fgmK c) (n := c) g l idx)
            (readTable (m := 2 * fgmK c) (n := c) s l idx)
        let y := readTable (m := 2 * fgmK c) (n := p) wij l
        if f u y then 1 else 0)).all id

end FGM

end NPOracle.H2Lowness
