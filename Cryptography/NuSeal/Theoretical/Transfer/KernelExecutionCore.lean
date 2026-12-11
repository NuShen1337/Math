import Theoretical.Transfer.CryptographicKernels
import MathlibImports

/-!
# Finite operational programs with explicitly named primitive calls

The syntax contains no constructor for an arbitrary output kernel. Primitive
operations are supplied by a separate typed signature. Their interpretation is
an explicit assumption and is not a claim that they are efficiently realizable.
The finite execution space records only the branch that was actually executed.
-/
namespace NuSeal.KernelExecutionCore

open FiniteRealLaw
open scoped BigOperators

/-- A typed signature must be fixed before programs are written. -/
abbrev Semantics (Op : Type → Type) := ∀ {A : Type} [Fintype A], Op A → FiniteRealLaw A

/-- Straight-line finite probabilistic programs with data-dependent continuations.
Pure maps and host-language branches do not assert a machine-time bound. -/
inductive Program (Op : Type → Type) : Type → Type 1
  | pure {A : Type} (a : A) : Program Op A
  | call {A : Type} [Fintype A] (op : Op A) : Program Op A
  | map {A B : Type} [Fintype A] (f : A → B) (p : Program Op A) : Program Op B
  | bind {A B : Type} [Fintype A] (p : Program Op A)
      (k : A → Program Op B) : Program Op B
  | independent {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
      (body : I → Program Op A) : Program Op (I → A)

namespace Program

noncomputable def eval {Op : Type → Type} (sem : Semantics Op)
    {A : Type} (p : Program Op A) [finA : Fintype A] : FiniteRealLaw A := by
  revert finA
  induction p with
  | pure a => intro finA; exact FiniteRealLaw.pure a
  | call op => intro finA; exact @sem _ finA op
  | map f q ih => intro finB; exact (ih).map f
  | bind q k ih ihk => intro finB; exact ih.bind (fun a => ihk a)
  | @independent I B instI instD instB body ih =>
      intro finOut
      have h : finOut = Pi.instFintype := Subsingleton.elim _ _
      cases h
      exact FiniteRealLaw.independent (fun i => ih i)

variable {Op : Type → Type} {A B I : Type} [Fintype A] [Fintype B]

@[simp] theorem eval_pure (sem : Semantics Op) (a : A) :
    eval sem (.pure a) = FiniteRealLaw.pure a := rfl
@[simp] theorem eval_call (sem : Semantics Op) (op : Op A) :
    eval sem (.call op) = sem op := rfl
@[simp] theorem eval_map (sem : Semantics Op) (f : A → B) (p : Program Op A) :
    eval sem (.map f p) = (eval sem p).map f := rfl
@[simp] theorem eval_bind (sem : Semantics Op) (p : Program Op A)
    (k : A → Program Op B) :
    eval sem (.bind p k) = (eval sem p).bind (fun a => eval sem (k a)) := rfl
@[simp] theorem eval_independent [Fintype I] [DecidableEq I]
    (sem : Semantics Op) (body : I → Program Op A) :
    eval sem (.independent body) = FiniteRealLaw.independent (fun i => eval sem (body i)) := rfl

def branch (b : Bool) (yes no : Program Op A) : Program Op A := if b then yes else no
@[simp] theorem eval_branch (sem : Semantics Op) (b : Bool) (yes no : Program Op A) :
    eval sem (branch b yes no) = if b then eval sem yes else eval sem no := by
  cases b <;> rfl

end Program

/-- A dependent joint law: the second finite outcome space may depend on the
first actual outcome. No unselected continuation is sampled. -/
noncomputable def sigmaLaw {S : Type} [Fintype S] {T : S → Type}
    [∀ s, Fintype (T s)] (μ : FiniteRealLaw S)
    (K : ∀ s, FiniteRealLaw (T s)) : FiniteRealLaw (Sigma T) where
  weight st := μ.weight st.1 * (K st.1).weight st.2
  nonneg st := mul_nonneg (μ.nonneg st.1) ((K st.1).nonneg st.2)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, fun s => (K s).total, mul_one, μ.total]

theorem expect_sigmaLaw {S : Type} [Fintype S] {T : S → Type}
    [∀ s, Fintype (T s)] (μ : FiniteRealLaw S)
    (K : ∀ s, FiniteRealLaw (T s)) (f : Sigma T → ℝ) :
    (sigmaLaw μ K).expect f = μ.expect (fun s => (K s).expect (fun t => f ⟨s,t⟩)) := by
  simp only [expect, sigmaLaw, Fintype.sum_sigma, mul_assoc, Finset.mul_sum]

/-- A finite independent product with dependent outcome types. -/
noncomputable def piLaw {I : Type} [Fintype I] [DecidableEq I]
    {T : I → Type} [∀ i, Fintype (T i)]
    (K : ∀ i, FiniteRealLaw (T i)) : FiniteRealLaw (∀ i, T i) where
  weight xs := ∏ i, (K i).weight (xs i)
  nonneg xs := Finset.prod_nonneg fun i _ => (K i).nonneg (xs i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [fun i => (K i).total, Finset.prod_const_one]

theorem expect_piLaw_prod {I : Type} [Fintype I] [DecidableEq I]
    {T : I → Type} [∀ i, Fintype (T i)]
    (K : ∀ i, FiniteRealLaw (T i)) (f : ∀ i, T i → ℝ) :
    (piLaw K).expect (fun xs => ∏ i, f i (xs i)) = ∏ i, (K i).expect (f i) := by
  simp only [expect, piLaw, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (K i).weight x * f i x)).symm

theorem piLaw_map {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {T : I → Type} [∀ i, Fintype (T i)]
    (K : ∀ i, FiniteRealLaw (T i)) (f : ∀ i, T i → A) :
    (piLaw K).map (fun xs i => f i (xs i)) =
      FiniteRealLaw.independent (fun i => (K i).map (f i)) := by
  classical
  apply eq_of_weight_eq
  funext ys
  rw [map_weight_prob]
  have heq : (fun xs : ∀ i, T i => (fun i => f i (xs i)) = ys) =
      (fun xs => ∀ i, f i (xs i) = ys i) := by
    funext xs
    exact propext funext_iff
  rw [heq]
  change (piLaw K).expect (indicator (fun xs => ∀ i, f i (xs i) = ys i)) = _
  have hind : ∀ xs : ∀ i, T i,
      indicator (fun xs => ∀ i, f i (xs i) = ys i) xs =
        ∏ i, indicator (fun x => f i x = ys i) (xs i) := by
    intro xs
    by_cases h : ∀ i, f i (xs i) = ys i
    · simp [indicator, h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      simp only [indicator, h, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [(piLaw K).expect_congr hind, expect_piLaw_prod]
  simp only [FiniteRealLaw.independent, map_weight_prob, prob]

/-- A finite normalized law on complete execution paths, together with the
output and the ordered primitive-call transcript of each path. -/
structure Execution (Tag A : Type) where
  Space : Type
  finite : Fintype Space
  law : @FiniteRealLaw Space finite
  output : Space → A
  events : Space → List Tag

attribute [instance] Execution.finite

namespace Execution
variable {Tag A B I : Type}

noncomputable def pure (a : A) : Execution Tag A where
  Space := Unit
  finite := inferInstance
  law := FiniteRealLaw.pure ()
  output := fun _ => a
  events := fun _ => []

noncomputable def call [Fintype A] (μ : FiniteRealLaw A) (tag : Tag) : Execution Tag A where
  Space := A
  finite := inferInstance
  law := μ
  output := id
  events := fun _ => [tag]

noncomputable def map (f : A → B) (p : Execution Tag A) : Execution Tag B where
  Space := p.Space
  finite := p.finite
  law := p.law
  output := fun s => f (p.output s)
  events := p.events

noncomputable def bind (p : Execution Tag A) (k : A → Execution Tag B) : Execution Tag B where
  Space := (s : p.Space) × (k (p.output s)).Space
  finite := inferInstance
  law := sigmaLaw p.law (fun s => (k (p.output s)).law)
  output := fun st => (k (p.output st.1)).output st.2
  events := fun st => p.events st.1 ++ (k (p.output st.1)).events st.2

noncomputable def independent [Fintype I] [DecidableEq I]
    (body : I → Execution Tag A) : Execution Tag (I → A) where
  Space := ∀ i, (body i).Space
  finite := inferInstance
  law := piLaw (fun i => (body i).law)
  output := fun xs i => (body i).output (xs i)
  events := fun xs => Finset.univ.toList.flatMap (fun i => (body i).events (xs i))

noncomputable def outputLaw [Fintype A] (p : Execution Tag A) : FiniteRealLaw A :=
  p.law.map p.output

theorem outputLaw_pure [Fintype A] (a : A) :
    (pure a : Execution Tag A).outputLaw = FiniteRealLaw.pure a := by
  apply eq_of_expect_eq
  intro f
  change ((FiniteRealLaw.pure ()).map (fun _ : Unit => a)).expect f = _
  simp only [FiniteRealLaw.expect_map, expect_pure]

theorem outputLaw_call [Fintype A] (μ : FiniteRealLaw A) (tag : Tag) :
    (call μ tag).outputLaw = μ := by
  apply eq_of_expect_eq
  intro f
  change (μ.map id).expect f = μ.expect f
  exact FiniteRealLaw.expect_map μ id f

theorem outputLaw_map [Fintype A] [Fintype B] (f : A → B) (p : Execution Tag A) :
    (map f p).outputLaw = p.outputLaw.map f := by
  apply eq_of_expect_eq
  intro test
  dsimp only [outputLaw, map]
  simp only [FiniteRealLaw.expect_map]
  exact FiniteRealLaw.expect_map p.law _ test

theorem outputLaw_bind [Fintype A] [Fintype B]
    (p : Execution Tag A) (k : A → Execution Tag B) :
    (bind p k).outputLaw = p.outputLaw.bind (fun a => (k a).outputLaw) := by
  apply eq_of_expect_eq
  intro f
  dsimp only [outputLaw, bind]
  simp only [FiniteRealLaw.expect_map, expect_bind]
  exact (FiniteRealLaw.expect_map (sigmaLaw p.law _) _ f).trans (expect_sigmaLaw _ _ _)

theorem outputLaw_independent [Fintype I] [DecidableEq I] [Fintype A]
    (body : I → Execution Tag A) :
    (independent body).outputLaw =
      FiniteRealLaw.independent (fun i => (body i).outputLaw) :=
  piLaw_map (fun i => (body i).law) (fun i => (body i).output)

end Execution

namespace Program

/-- Operational interpretation: every primitive output is sampled once, bind
retains only its selected continuation, and loops use fresh independent paths. -/
noncomputable def execute {Op : Type → Type} {Tag : Type}
    (sem : Semantics Op) (tag : ∀ {A}, Op A → Tag)
    {A : Type} (p : Program Op A) : Execution Tag A := by
  induction p with
  | pure a => exact Execution.pure a
  | call op => exact Execution.call (sem op) (tag op)
  | map f p ih => exact Execution.map f ih
  | bind p k ih ihk => exact Execution.bind ih ihk
  | independent body ih => exact Execution.independent ih

/-- Exact output marginal of the normalized finite execution-path law. -/
theorem execute_outputLaw {Op : Type → Type} {Tag A : Type}
    (sem : Semantics Op) (tag : ∀ {A}, Op A → Tag)
    (p : Program Op A) [finA : Fintype A] :
    (execute sem tag p).outputLaw = eval sem p := by
  revert finA
  induction p with
  | pure a => intro finA; exact Execution.outputLaw_pure a
  | @call A fin op =>
      intro finA
      cases Subsingleton.elim finA fin
      exact Execution.outputLaw_call (sem op) (tag op)
  | map f p ih =>
      intro finB
      rw [eval_map]
      exact (Execution.outputLaw_map f _).trans (congrArg (fun μ => μ.map f) ih)
  | bind p k ih ihk =>
      intro finB
      rw [eval_bind]
      change (Execution.bind _ _).outputLaw = _
      rw [Execution.outputLaw_bind]
      change (execute sem tag p).outputLaw.bind (fun a => (execute sem tag (k a)).outputLaw) = _
      rw [ih]
      congr 1
      funext a
      exact ihk a
  | @independent I B finI decI finB body ih =>
      intro finOut
      cases Subsingleton.elim finOut (Pi.instFintype : Fintype (I → B))
      rw [eval_independent]
      change (Execution.independent _).outputLaw = _
      rw [Execution.outputLaw_independent]
      congr 1
      funext i
      exact ih i

end Program

/-- Sum of explicit primitive-event prices. It does not charge host-language
maps or claim a bound on the cost of realizing a primitive. -/
def traceCost {Tag : Type} (price : Tag → Nat) (events : List Tag) : Nat :=
  (events.map price).sum

@[simp] theorem traceCost_nil {Tag : Type} (price : Tag → Nat) :
    traceCost price [] = 0 := rfl
@[simp] theorem traceCost_singleton {Tag : Type} (price : Tag → Nat) (tag : Tag) :
    traceCost price [tag] = price tag := by simp [traceCost]
@[simp] theorem traceCost_append {Tag : Type} (price : Tag → Nat) (xs ys : List Tag) :
    traceCost price (xs ++ ys) = traceCost price xs + traceCost price ys := by
  simp [traceCost]

theorem traceCost_flatMap {Tag I : Type} (price : Tag → Nat)
    (xs : List I) (events : I → List Tag) :
    traceCost price (xs.flatMap events) = (xs.map (fun i => traceCost price (events i))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem traceCost_independent {Tag A I : Type} [Fintype I] [DecidableEq I]
    (price : Tag → Nat) (body : I → Execution Tag A)
    (xs : (Execution.independent body).Space) :
    traceCost price ((Execution.independent body).events xs) =
      ∑ i, traceCost price ((body i).events (xs i)) := by
  change traceCost price (Finset.univ.toList.flatMap _) = _
  rw [traceCost_flatMap, Finset.sum_map_toList]

namespace Program

variable {Op : Type → Type} {Tag A B I : Type}

@[simp] theorem execute_pure (sem : Semantics Op) (tag : ∀ {A}, Op A → Tag) (a : A) :
    execute sem tag (.pure a) = Execution.pure a := rfl
@[simp] theorem execute_call [Fintype A] (sem : Semantics Op)
    (tag : ∀ {A}, Op A → Tag) (op : Op A) :
    execute sem tag (.call op) = Execution.call (sem op) (tag op) := rfl
@[simp] theorem execute_map [Fintype A] (sem : Semantics Op)
    (tag : ∀ {A}, Op A → Tag) (f : A → B) (p : Program Op A) :
    execute sem tag (.map f p) = Execution.map f (execute sem tag p) := rfl
@[simp] theorem execute_bind [Fintype A] (sem : Semantics Op)
    (tag : ∀ {A}, Op A → Tag) (p : Program Op A) (k : A → Program Op B) :
    execute sem tag (.bind p k) =
      Execution.bind (execute sem tag p) (fun a => execute sem tag (k a)) := rfl
@[simp] theorem execute_independent [Fintype I] [DecidableEq I] [Fintype A]
    (sem : Semantics Op) (tag : ∀ {A}, Op A → Tag) (body : I → Program Op A) :
    execute sem tag (.independent body) =
      Execution.independent (fun i => execute sem tag (body i)) := rfl

/-- A structural certificate for lower and upper primitive-event cost on every
execution path, including zero-weight paths. -/
inductive CostBounds (cost : ∀ {A}, Op A → Nat) :
    {A : Type} → Program Op A → Nat → Nat → Prop
  | pure {A : Type} (a : A) : CostBounds @cost (.pure a) 0 0
  | call {A : Type} [Fintype A] (op : Op A) : CostBounds @cost (.call op) (cost op) (cost op)
  | map {A B : Type} [Fintype A] (f : A → B) {p : Program Op A} {lo hi : Nat}
      (hp : CostBounds @cost p lo hi) : CostBounds @cost (.map f p) lo hi
  | bind {A B : Type} [Fintype A] {p : Program Op A} {k : A → Program Op B}
      {lo₁ hi₁ lo₂ hi₂ : Nat} (hp : CostBounds @cost p lo₁ hi₁)
      (hk : ∀ a, CostBounds @cost (k a) lo₂ hi₂) :
      CostBounds @cost (.bind p k) (lo₁ + lo₂) (hi₁ + hi₂)
  | independent {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
      {body : I → Program Op A} {lo hi : I → Nat}
      (hb : ∀ i, CostBounds @cost (body i) (lo i) (hi i)) :
      CostBounds @cost (.independent body) (∑ i, lo i) (∑ i, hi i)
  | weaken {A : Type} {p : Program Op A} {lo hi lo' hi' : Nat}
      (hp : CostBounds @cost p lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
      CostBounds @cost p lo' hi'

abbrev ExactCost (cost : ∀ {A}, Op A → Nat) (p : Program Op A) (n : Nat) :=
  CostBounds @cost p n n

abbrev UpperBound (cost : ∀ {A}, Op A → Nat) (p : Program Op A) (n : Nat) :=
  CostBounds @cost p 0 n

/-- Certified syntactic prices bound the actual ordered execution transcript.
This statement requires no positivity premise on the path's probability. -/
theorem CostBounds.sound (sem : Semantics Op) (tag : ∀ {A}, Op A → Tag)
    (price : Tag → Nat) {p : Program Op A} {lo hi : Nat}
    (h : CostBounds (fun op => price (tag op)) p lo hi)
    (s : (execute sem tag p).Space) :
    lo ≤ traceCost price ((execute sem tag p).events s) ∧
      traceCost price ((execute sem tag p).events s) ≤ hi := by
  induction h with
  | pure a => simp [Execution.pure]
  | call op => simp [Execution.call]
  | map f hp ih => exact ih s
  | bind hp hk ih ihk =>
      obtain ⟨hpl, hpu⟩ := ih s.1
      obtain ⟨hkl, hku⟩ := ihk _ s.2
      change _ ≤ traceCost price (_ ++ _) ∧ traceCost price (_ ++ _) ≤ _
      rw [traceCost_append]
      exact ⟨Nat.add_le_add hpl hkl, Nat.add_le_add hpu hku⟩
  | independent hb ih =>
      change (Execution.independent _).Space at s
      change _ ≤ traceCost price ((Execution.independent _).events s) ∧
        traceCost price ((Execution.independent _).events s) ≤ _
      rw [traceCost_independent]
      exact ⟨Finset.sum_le_sum (fun i _ => (ih i (s i)).1),
        Finset.sum_le_sum (fun i _ => (ih i (s i)).2)⟩
  | weaken hp hlo hhi ih =>
      exact ⟨hlo.trans (ih s).1, (ih s).2.trans hhi⟩

theorem ExactCost.sound (sem : Semantics Op) (tag : ∀ {A}, Op A → Tag)
    (price : Tag → Nat) {p : Program Op A} {n : Nat}
    (h : ExactCost (fun op => price (tag op)) p n)
    (s : (execute sem tag p).Space) :
    traceCost price ((execute sem tag p).events s) = n :=
  Nat.le_antisymm (CostBounds.sound sem tag price h s).2
    (CostBounds.sound sem tag price h s).1

end Program

namespace Execution
variable {Tag A : Type}

/-- The finite range of complete output/transcript pairs. Different internal
paths with the same pair are merged by pushforward, with their weights added. -/
abbrev Transcript (p : Execution Tag A) :=
  Set.range (fun s : p.Space => (p.output s, p.events s))

def toTranscript (p : Execution Tag A) (s : p.Space) : p.Transcript :=
  ⟨(p.output s, p.events s), ⟨s, rfl⟩⟩

noncomputable instance transcriptFinite (p : Execution Tag A) : Fintype p.Transcript := by
  classical
  apply Fintype.ofSurjective p.toTranscript
  rintro ⟨t, s, hs⟩
  exact ⟨s, Subtype.ext hs⟩

/-- An actual normalized law on the finite output/transcript space. -/
noncomputable def transcriptLaw (p : Execution Tag A) : FiniteRealLaw p.Transcript :=
  p.law.map p.toTranscript

/-- Marginalizing the event list gives exactly the execution output law. -/
theorem transcriptLaw_output [Fintype A] (p : Execution Tag A) :
    p.transcriptLaw.map (fun t => t.val.1) = p.outputLaw := by
  apply eq_of_expect_eq
  intro f
  simp [transcriptLaw, outputLaw, FiniteRealLaw.expect_map, toTranscript]

/-- Every positive-probability output has a positive-probability complete path.
The claim is about the law's actual support, not only syntactic reachability. -/
theorem output_support [Fintype A] (p : Execution Tag A) (a : A)
    (ha : 0 < p.outputLaw.weight a) :
    ∃ s : p.Space, 0 < p.law.weight s ∧ p.output s = a := by
  classical
  by_contra hn
  have hz : ∀ s : p.Space, (if p.output s = a then p.law.weight s else 0) = 0 := by
    intro s
    split
    · rename_i heq
      apply le_antisymm _ (p.law.nonneg s)
      exact not_lt.mp (fun hpos => hn ⟨s, hpos, heq⟩)
    · rfl
  have hout : p.outputLaw.weight a = 0 := by
    simp only [outputLaw, FiniteRealLaw.map, hz, Finset.sum_const_zero]
  rw [hout] at ha
  exact (lt_irrefl 0) ha

/-- Expected weighted primitive-call clock, retaining every execution branch. -/
noncomputable def expectedClock (p : Execution Tag A) (price : Tag → Nat) : ℝ :=
  p.law.expect (fun s => (traceCost price (p.events s) : ℝ))

end Execution

namespace Program
variable {Op : Type → Type} {Tag A : Type}

/-- Exact equality at the level of the finite transcript law, not merely a
witness that an output could arise in a syntactic execution. -/
theorem execute_transcriptLaw_output [Fintype A]
    (sem : Semantics Op) (tag : ∀ {A}, Op A → Tag) (p : Program Op A) :
    (execute sem tag p).transcriptLaw.map (fun t => t.val.1) = eval sem p :=
  (Execution.transcriptLaw_output _).trans (execute_outputLaw sem tag p)

theorem eval_support [Fintype A] (sem : Semantics Op)
    (tag : ∀ {A}, Op A → Tag) (p : Program Op A) (a : A)
    (ha : 0 < (eval sem p).weight a) :
    ∃ s : (execute sem tag p).Space,
      0 < (execute sem tag p).law.weight s ∧ (execute sem tag p).output s = a := by
  apply Execution.output_support
  simpa only [execute_outputLaw] using ha

theorem CostBounds.expectedClock (sem : Semantics Op) (tag : ∀ {A}, Op A → Tag)
    (price : Tag → Nat) {p : Program Op A} {lo hi : Nat}
    (h : CostBounds (fun op => price (tag op)) p lo hi) :
    (lo : ℝ) ≤ (execute sem tag p).expectedClock price ∧
      (execute sem tag p).expectedClock price ≤ (hi : ℝ) := by
  constructor
  · calc
      (lo : ℝ) = (execute sem tag p).law.expect (fun _ => (lo : ℝ)) :=
        ((execute sem tag p).law.expect_const _).symm
      _ ≤ _ := (execute sem tag p).law.expect_mono (fun s =>
        Nat.cast_le.mpr (CostBounds.sound sem tag price h s).1)
  · exact (execute sem tag p).law.expect_le_const (fun s =>
      Nat.cast_le.mpr (CostBounds.sound sem tag price h s).2)

theorem ExactCost.expectedClock (sem : Semantics Op) (tag : ∀ {A}, Op A → Tag)
    (price : Tag → Nat) {p : Program Op A} {n : Nat}
    (h : ExactCost (fun op => price (tag op)) p n) :
    (execute sem tag p).expectedClock price = (n : ℝ) :=
  le_antisymm (CostBounds.expectedClock sem tag price h).2
    (CostBounds.expectedClock sem tag price h).1

end Program

end NuSeal.KernelExecutionCore
