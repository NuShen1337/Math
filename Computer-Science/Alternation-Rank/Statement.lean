import Std

/-! The finite transcript model and the statements shared by Challenge and Solution. -/

namespace NPOracle

abbrev Transcript (n : Nat) := Fin n → Bool
abbrev History {n : Nat} (i : Fin n) := Fin i.val → Bool
abbrev System (n : Nat) := (i : Fin n) → History i → Prop

def history {n : Nat} (x : Transcript n) (i : Fin n) : History i :=
  fun j => x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

structure SignedDAG (n : Nat) where
  pos : (i : Fin n) → Fin i.val → Prop
  neg : (i : Fin n) → Fin i.val → Prop

variable {n : Nat}

/-- Conditions from both signs apply when both edges are present. -/
def LocalLE (G : SignedDAG n) (i : Fin n) (p q : History i) : Prop :=
  ∀ j, (G.pos i j → p j = true → q j = true) ∧
       (G.neg i j → q j = true → p j = true)

def Respects (G : SignedDAG n) (F : System n) : Prop :=
  ∀ i p q, LocalLE G i p q → F i p → F i q

def OneCoordinate {n : Nat} {i : Fin n} (p q : History i) (j : Fin i.val) : Prop :=
  ∀ k, k ≠ j → p k = q k

def ContainsSemanticSigns (G : SignedDAG n) (F : System n) : Prop :=
  ∀ i p q j, OneCoordinate p q j → ¬ F i p → F i q →
    (p j = false → q j = true → G.pos i j) ∧
    (p j = true → q j = false → G.neg i j)

def Below (F H : System n) : Prop :=
  ∀ i p, F i p → H i p

/-- A transcript may omit YES answers. Each asserted YES must be true. -/
def CertifiedBefore (F : System n) (x : Transcript n) (k : Nat) : Prop :=
  ∀ i, i.val < k → x i = true → F i (history x i)

def Certified (F : System n) (x : Transcript n) : Prop :=
  CertifiedBefore F x n

def Runs (F : System n) (x : Transcript n) : Prop :=
  ∀ i, x i = true ↔ F i (history x i)


/-- Canonical answers, obtained by evaluating each local question on its earlier answers. -/
noncomputable def run {n : Nat} (F : System n) (i : Fin n) : Bool :=
  letI := Classical.propDecidable
  decide (F i (fun j => run F ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))
termination_by i.val

def Enable (G : SignedDAG n) (x : Transcript n) : System n :=
  fun i p => x i = true ∧ LocalLE G i (history x i) p

def Compatible (G : SignedDAG n) (x y : Transcript n) : Prop :=
  ∀ i, x i = true → LocalLE G i (history x i) (history y i) → y i = true

def SystemChain {m : Nat} (F : Fin m → System n) : Prop :=
  ∀ a b, a ≤ b → Below (F a) (F b)

def TranscriptChain {m : Nat} (G : SignedDAG n) (v : Fin m → Transcript n) : Prop :=
  ∀ a b, a < b → Compatible G (v a) (v b)

def zeroTranscript (n : Nat) : Transcript n := fun _ => false

def topSystem (n : Nat) : System n := fun _ _ => True

def bottomSystem (n : Nat) : System n := fun _ _ => False

/-- Big-endian binary value of a transcript. -/
def binaryValue : {n : Nat} → Transcript n → Nat
  | 0, _ => 0
  | n + 1, x => (if x 0 then 2 ^ n else 0) + binaryValue (fun j : Fin n => x j.succ)

/-- The n-bit big-endian encoding of a number, truncated modulo 2^n. -/
def binaryTranscript : (n : Nat) → Nat → Transcript n
  | 0, _ => Fin.elim0
  | n + 1, k => Fin.cases (decide (2 ^ n ≤ k % (2 ^ (n + 1))))
      (binaryTranscript n k)

def prefixChanges (g : Nat → Bool) (k : Nat) : Nat :=
  ((List.range k).map (fun i => if g i = g (i + 1) then 0 else 1)).sum

/-- Four consecutive inputs encode one assignment. Only offset one can output YES. -/
def countGadget (g : Transcript n → Bool) (x : Transcript (n + 2)) : Bool :=
  g (binaryTranscript n (binaryValue x / 4)) && (binaryValue x % 4 == 1)

def acceptingAssignments (g : Transcript n → Bool) : Nat :=
  ((List.range (2 ^ n)).map (fun k => if g (binaryTranscript n k) then 1 else 0)).sum

def Alternates {k : Nat} (g : Transcript n → Bool) (v : Fin (k + 1) → Transcript n) : Prop :=
  ∀ j : Fin k, g (v j.castSucc) ≠ g (v j.succ)

/-- The first k flips on a chain starting at the bottom, with all systems bounded by H. -/
def RankAtLeast (G : SignedDAG n) (g : Transcript n → Bool) (H : System n) (k : Nat) : Prop :=
  ∃ (F : Fin (k + 1) → System n) (v : Fin (k + 1) → Transcript n),
    v 0 = zeroTranscript n ∧ Alternates g v ∧ SystemChain F ∧
    ∀ a, Respects G (F a) ∧ Below (F a) H ∧ Runs (F a) (v a)

def IsRank (G : SignedDAG n) (g : Transcript n → Bool) (H : System n) (k : Nat) : Prop :=
  RankAtLeast G g H k ∧ ∀ l, RankAtLeast G g H l → l ≤ k

abbrev Block (n : Nat) := Bool → Transcript n

/-- The false coordinate opens a block. The true coordinate returns to the bottom output. -/
def LegalBlock (G : SignedDAG n) (g : Transcript n → Bool) (H : System n)
    (b : Block n) : Prop :=
  binaryValue (b false) < binaryValue (b true) ∧ Compatible G (b false) (b true) ∧
  g (b false) ≠ g (zeroTranscript n) ∧ g (b true) = g (zeroTranscript n) ∧
  ∀ t, Certified H (b t)

def BlocksBefore (G : SignedDAG n) (a b : Block n) : Prop :=
  binaryValue (a true) < binaryValue (b false) ∧ ∀ x y, Compatible G (a x) (b y)

/-- An independent block family in increasing order of its opening transcripts. -/
def IndependentBlocks (G : SignedDAG n) (g : Transcript n → Bool) (H : System n) (k : Nat) : Prop :=
  ∃ b : Fin k → Block n, (∀ i, LegalBlock G g H (b i)) ∧
    ∀ i j, i < j → BlocksBefore G (b i) (b j)

def IsIndependenceNumber (G : SignedDAG n) (g : Transcript n → Bool) (H : System n)
    (k : Nat) : Prop :=
  IndependentBlocks G g H k ∧ ∀ l, IndependentBlocks G g H l → l ≤ k

def Activate (G : SignedDAG n) (F : System n) (x : Transcript n) (i : Fin n) : System n :=
  fun j p => F j p ∨ (j = i ∧ LocalLE G j (history x j) p)

def Activation (G : SignedDAG n) (F H : System n) : Prop :=
  ∃ x i, Runs F x ∧ x i = false ∧ H = Activate G F x i

inductive ActivationChain (G : SignedDAG n) : System n → System n → Prop where
  | refl (F) : ActivationChain G F F
  | cons {F H J} : Activation G F H → ActivationChain G H J → ActivationChain G F J

noncomputable def OutputChange (g : Transcript n → Bool) (F H : System n) : Nat :=
  if g (run F) = g (run H) then 0 else 1

inductive CountedActivation (G : SignedDAG n) (g : Transcript n → Bool) :
    System n → System n → Nat → Prop where
  | refl (F) : CountedActivation G g F F 0
  | cons {F J H k} : Activation G F J → CountedActivation G g J H k →
      CountedActivation G g F H (OutputChange g F J + k)

def IsActivationValue (G : SignedDAG n) (g : Transcript n → Bool)
    (F H : System n) (l : Nat) : Prop :=
  (∃ J, Below J H ∧ CountedActivation G g F J l) ∧
    ∀ J k, Below J H → CountedActivation G g F J k → k ≤ l

noncomputable def activationOptions (G : SignedDAG n) (g : Transcript n → Bool)
    (V : System n → Nat) (F : System n) : List Nat :=
  (List.finRange n).map fun i =>
    if run F i = false then
      OutputChange g F (Activate G F (run F) i) + V (Activate G F (run F) i)
    else 0

inductive PositivePath (G : SignedDAG n) : Fin n → Fin n → Prop where
  | nil (i) : PositivePath G i i
  | snoc {i j k} (h : j.val < k.val) :
      PositivePath G i j → G.pos k ⟨j.val, h⟩ → PositivePath G i k

/-- A derived edge is a negative edge followed by any number of positive edges. -/
def Derived (G : SignedDAG n) (i j : Fin n) : Prop :=
  ∃ (k : Fin n) (h : i.val < k.val),
    G.neg k ⟨i.val, h⟩ ∧ PositivePath G k j

theorem positivePath_le {G : SignedDAG n} {i j : Fin n} (h : PositivePath G i j) :
    i.val ≤ j.val := by
  induction h with
  | nil => exact Nat.le_refl _
  | snoc hjk _ _ ih => exact Nat.le_trans ih (Nat.le_of_lt hjk)

theorem derived_lt {G : SignedDAG n} {i j : Fin n} (h : Derived G i j) : i.val < j.val := by
  obtain ⟨_, h₀, _, h₁⟩ := h
  exact Nat.lt_of_lt_of_le h₀ (positivePath_le h₁)

/-- The argument lists the vertices after the fixed starting vertex.
Every derived edge goes forward, so a walk cannot repeat a vertex. -/
inductive DerivedWalk (G : SignedDAG n) : Fin n → List (Fin n) → Prop where
  | stop (i) : DerivedWalk G i []
  | step {i j xs} : Derived G i j → DerivedWalk G j xs → DerivedWalk G i (j :: xs)

/-- Enumerate paths of the derived graph rather than paths witnessing a derived edge.
Each ordered pair of vertices determines at most one branch of the enumeration. -/
noncomputable def derivedPaths (G : SignedDAG n) (i : Fin n) : List (List (Fin n)) :=
  letI := Classical.propDecidable
  [] :: (List.finRange n).flatMap fun j =>
    if _h : Derived G i j then (derivedPaths G j).map (j :: ·) else []
termination_by n - i.val
decreasing_by
  have := derived_lt _h
  omega

def total {k : Nat} (f : Fin k → Nat) : Nat :=
  ((List.finRange k).map f).sum

noncomputable def indicator (p : Prop) (w : Nat) : Nat :=
  letI := Classical.propDecidable
  if p then w else 0

def WeightEquation (G : SignedDAG n) (w : Fin n → Nat) : Prop :=
  ∀ i, w i = 1 + total (fun j => indicator (Derived G i j) (w j))

noncomputable def score (w : Fin n → Nat) (x : Transcript n) : Nat :=
  total fun i => if x i then w i else 0

def Omitted (a b : Transcript n) (i : Fin n) : Prop :=
  a i = true ∧ b i = false

def Drop (G : SignedDAG n) (a b : Transcript n) : Prop :=
  a ≠ b ∧ ∃ F, Respects G F ∧ Runs F a ∧ Certified F b

inductive DropChain (G : SignedDAG n) : Nat → Transcript n → Transcript n → Prop where
  | nil (x) : DropChain G 0 x x
  | cons {k x y z} : Drop G x y → DropChain G k y z → DropChain G (k + 1) x z

def UniversalScore (G : SignedDAG n) (s : Transcript n → Int) : Prop :=
  ∀ a b, Drop G a b → s b < s a

def RelativeValid (G : SignedDAG n) (F : System n) : Prop :=
  ∀ i x y, CertifiedBefore F x i.val → CertifiedBefore F y i.val →
    LocalLE G i (history x i) (history y i) → F i (history x i) → F i (history y i)

def AgreesOnCertified (F H : System n) : Prop :=
  ∀ i x, CertifiedBefore F x i.val → (F i (history x i) ↔ H i (history x i))

def SameCertificates (F H : System n) : Prop :=
  ∀ x, Certified F x ↔ Certified H x

def Completion (G : SignedDAG n) (F : System n) : System n :=
  fun i p => ∃ x, CertifiedBefore F x i.val ∧ F i (history x i) ∧
    LocalLE G i (history x i) p

/-- The least attainable rank over all certificate-equivalent signed graphs. -/
def IsOptimalCertifiedRank (F : System n) (g : Transcript n → Bool) (k : Nat) : Prop :=
  (∃ G, RelativeValid G F ∧ IsRank G g (Completion G F) k) ∧
  ∀ G l, RelativeValid G F → IsRank G g (Completion G F) l → k ≤ l

/-- Exact ordered-parity search on an interval of length l. A batch of k thresholds
can partition it into at most k+1 consecutive subintervals, each with its own continuation. -/
inductive ExactIntervalSearch : Nat → Nat → Nat → Prop where
  | stop {r m l} : l ≤ 1 → ExactIntervalSearch r m l
  | batch {r m k l} (parts : List Nat) : parts.length ≤ k + 1 → parts.sum = l →
      (∀ s ∈ parts, ExactIntervalSearch r m s) → ExactIntervalSearch (r + 1) (k + m) l

def BatchCapacity (r m l : Nat) : Prop :=
  ∃ schedule : List Nat, schedule.length = r ∧ schedule.sum ≤ m ∧
    l ≤ (schedule.map (fun k => k + 1)).prod

/-- Integer-balanced round allocation, with the zero-round convention of one leaf. -/
def balancedCapacity (r m : Nat) : Nat :=
  if r = 0 then 1 else
    let u := m / r
    let v := m % r
    (u + 1) ^ (r - v) * (u + 2) ^ v

def BlocksComparison (G : SignedDAG n) (i : Fin n) (p q : History i) : Prop :=
  ∃ j, (G.pos i j ∧ p j = true ∧ q j = false) ∨
       (G.neg i j ∧ p j = false ∧ q j = true)

def HitsCertificateConflicts (G : SignedDAG n) (F : System n) : Prop :=
  ∀ i x y, CertifiedBefore F x i.val → CertifiedBefore F y i.val →
    F i (history x i) → ¬ F i (history y i) →
    BlocksComparison G i (history x i) (history y i)

abbrev ConflictGraph (v : Nat) := Fin v → Fin v → Bool
abbrev Strategy (slots v : Nat) := Fin slots → Option (Fin v)

def LabelsAgree {v : Nat} (a b : Option (Fin v)) : Bool :=
  match a, b with
  | some x, some y => x == y
  | _, _ => false

def LabelsConflict {v : Nat} (C : ConflictGraph v) (a b : Option (Fin v)) : Bool :=
  match a, b with
  | some x, some y => (x == y) || C x y
  | _, _ => false

def IndependentStrategy {slots v : Nat} (C : ConflictGraph v) (p : Strategy slots v) : Prop :=
  ∀ i j, i ≠ j → LabelsConflict C (p i) (p j) = false

def activeCount {slots v : Nat} (p : Strategy slots v) : Nat :=
  total fun i => if (p i).isSome then 1 else 0

def GameAccepts {slots v : Nat} (C : ConflictGraph v) (p q : Strategy slots v)
    (i j : Fin slots) : Bool :=
  if i = j then LabelsAgree (p i) (q j) else !LabelsConflict C (p i) (q j)

def acceptCount {slots v : Nat} (C : ConflictGraph v) (p q : Strategy slots v) : Nat :=
  total fun i => total fun j => if GameAccepts C p q i j then 1 else 0

noncomputable def offDiagonalRejections {slots v : Nat}
    (C : ConflictGraph v) (p q : Strategy slots v) : Nat :=
  total fun i => total fun j => indicator (i ≠ j ∧ LabelsConflict C (p i) (q j) = true) 1

def IsSlotIndependentNumber {v : Nat} (C : ConflictGraph v) (slots k : Nat) : Prop :=
  (∃ p : Strategy slots v, IndependentStrategy C p ∧ activeCount p = k) ∧
  ∀ p : Strategy slots v, IndependentStrategy C p → activeCount p ≤ k

def IsGraphIndependenceNumber {v : Nat} (C : ConflictGraph v) (k : Nat) : Prop :=
  (∃ xs : List (Fin v), xs.length = k ∧ xs.Pairwise (fun x y => x ≠ y ∧ C x y = false)) ∧
  ∀ xs : List (Fin v), xs.Pairwise (fun x y => x ≠ y ∧ C x y = false) → xs.length ≤ k

abbrev Witnesses (labels marks : Nat) := Fin labels → Fin marks
abbrev Address (labels marks : Nat) := Fin labels × Fin marks

def Marked {labels marks : Nat} (active : Fin labels → Prop) (z : Witnesses labels marks)
    (a : Address labels marks) : Prop :=
  active a.1 ∧ z a.1 = a.2

def MemberTest {labels marks : Nat} (O : Address labels marks → Prop)
    (test : Address labels marks × Bool) : Prop :=
  O test.1 ↔ test.2 = true

def AcceptsBranch {labels marks : Nat} (O : Address labels marks → Prop)
    (branch : List (Address labels marks × Bool)) : Prop :=
  ∀ a ∈ branch, MemberTest O a

def BranchQuery {labels marks : Nat}
    (branches : List (Address labels marks × Bool) → Prop)
    (O : Address labels marks → Prop) : Prop :=
  ∃ br, branches br ∧ AcceptsBranch O br

def SuccessorEnvelope {S : Type} (le : S → S → Prop) (Q : S → Prop) (F : S) : Prop :=
  ∀ H, le F H → Q H

/-- An inactive address could change the accepting trace if it becomes marked. -/
def NewlyMarked {labels marks : Nat} (active : Fin labels → Prop)
    (z : Witnesses labels marks) (a : Address labels marks) : Prop :=
  ¬ active a.1 ∧ z a.1 = a.2

def parityLabel {a : Nat} (i : Fin (a + 1)) : Bool := i.val % 2 == 1

def CompleteNegative (n : Nat) : SignedDAG n where
  pos := fun _ _ => False
  neg := fun _ _ => True

noncomputable def wordChanges {a : Nat} (w : Fin (a + 1) → Bool) : Nat :=
  total fun i : Fin a => indicator (w i.castSucc ≠ w i.succ) 1

noncomputable def positionCorrect {a draws : Nat} (words : Fin draws → Fin (a + 1) → Bool)
    (i : Fin (a + 1)) : Nat :=
  total fun d => indicator (words d i = parityLabel i) 1

/-- A rational minimax value, represented by an attained ratio wins/draws. -/
def ExactWordSuccess (a K draws wins : Nat) : Prop :=
  (∃ words : Fin draws → Fin (a + 1) → Bool,
    (∀ d, wordChanges (words d) ≤ K) ∧ ∀ i, positionCorrect words i = wins) ∧
  ∀ (samples : Nat) (words : Fin samples → Fin (a + 1) → Bool) (correct : Nat),
    (∀ d, wordChanges (words d) ≤ K) → (∀ i, correct ≤ positionCorrect words i) →
    draws * correct ≤ samples * wins

def UniqueOutputAt {T Y : Type} (cert : T → Prop) (value : T → Int)
    (output : T → Y) (y : Y) (cut : Int) : Prop :=
  (∃ tau, cert tau ∧ cut ≤ value tau) ∧
  ∀ tau, cert tau → cut ≤ value tau → output tau = y

noncomputable def phaseChangeMass {a words : Nat} (s : Fin words → Fin (a + 1) → Bool)
    (w : Fin words → Nat) (i : Fin a) : Nat :=
  total fun u => indicator (s u i.castSucc ≠ s u i.succ) (w u)

structure CompatibleSystem {n : Nat} (G : SignedDAG n) where
  table : System n
  valid : Respects G table

def MonoSystemQuery {n : Nat} {G : SignedDAG n} (f : CompatibleSystem G → Bool) : Prop :=
  ∀ x y, Below x.table y.table → f x = true → f y = true

structure MonotoneTest (X : Type) (le : X → X → Prop) where
  answer : X → Bool
  preserves : ∀ x y, le x y → answer x = true → answer y = true

/-- Batches may have different sizes after different answers. Each path obeys the
same upper bound on rounds and total queries. -/
inductive MonotoneBatchPlan (X : Type) (le : X → X → Prop) : Nat → Nat → Type where
  | stop {r m : Nat} (b : Bool) : MonotoneBatchPlan X le r m
  | batch {r m : Nat} (qs : List (MonotoneTest X le))
      (next : List Bool → MonotoneBatchPlan X le r m) :
      MonotoneBatchPlan X le (r + 1) (qs.length + m)

namespace MonotoneBatchPlan

variable {X : Type} {le : X → X → Prop}

def eval : {r m : Nat} → MonotoneBatchPlan X le r m → X → Bool
  | _, _, .stop b, _ => b
  | _, _, .batch qs next, x => eval (next (qs.map fun q => q.answer x)) x

end MonotoneBatchPlan

abbrev SystemBatchPlan {n : Nat} (G : SignedDAG n) (r m : Nat) :=
  MonotoneBatchPlan (CompatibleSystem G) (fun x y => Below x.table y.table) r m

noncomputable def planCorrect {n draws r m : Nat} {G : SignedDAG n}
    (g : Transcript n → Bool) (plans : Fin draws → SystemBatchPlan G r m) (s : CompatibleSystem G) :
    Nat :=
  total fun d => indicator ((plans d).eval s = g (run s.table)) 1

def ExactMonotoneSuccess {n : Nat} (G : SignedDAG n) (g : Transcript n → Bool)
    (r m draws wins : Nat) : Prop :=
  (∃ plans : Fin draws → SystemBatchPlan G r m, ∀ s, planCorrect g plans s = wins) ∧
  ∀ (samples : Nat) (plans : Fin samples → SystemBatchPlan G r m) (correct : Nat),
    (∀ s, correct ≤ planCorrect g plans s) → draws * correct ≤ samples * wins

end NPOracle
