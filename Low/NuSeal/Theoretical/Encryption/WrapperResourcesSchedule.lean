import Theoretical.Encryption.WrapperResources

set_option backward.isDefEq.respectTransparency false

/-!
# Full-cost operational composition certificate for §§8.4 and 9.5

`Executes` is a trace semantics for sequential composition, fixed repetition,
and branches. The clock theorem requires a proved bound for EVERY concrete
subroutine transition. It does not turn a cost annotation into a QPT proof,
and does not assert that the `FiniteRealLaw` kernels realize this semantics.

The wrapper schedule is a worst-path envelope of the original algorithm.
A KE call always includes its online GC iO. The oracle encrypts only its
unselected real coordinates; the selected coordinate is supplied externally.
No operation represents either unused half of the proof-only coupling.
-/
namespace NuSeal.WrapperResources
open scoped BigOperators

inductive Operation where
  | inputParsing | isolationMask | sourceConstruction | sourceIO | comp | mKeyGen
  | outerFirst | attackH | keConstruction | onlineGCIO | keOuterSend | keFormat
  | encM | decoderPrep | decoderEval | oracleFormat | countArithmetic
  | relationParsing | relationVerify | ext | finalVerify | finalFormat
  deriving DecidableEq, Fintype

/-- Branches represent actual possible control flow, not extra executed calls. -/
inductive Schedule where
  | skip
  | call (operation : Operation)
  | seq (first second : Schedule)
  | repeat (count : Nat) (body : Schedule)
  | branch (left right : Schedule)

namespace Schedule

def cost (clock : Operation → Nat) : Schedule → Nat
  | .skip => 0
  | .call op => clock op
  | .seq p q => p.cost clock + q.cost clock
  | .repeat n p => n * p.cost clock
  | .branch p q => max (p.cost clock) (q.cost clock)

def calls (op : Operation) (p : Schedule) : Nat :=
  p.cost (fun actual => if actual = op then 1 else 0)

def steps (p : Schedule) : Nat := p.cost (fun _ => 1)

/-- State may include classical tapes and a quantum state. A supplied `step`
relation must describe genuine execution, including all charged work. -/
inductive Executes {State : Type*} (step : Operation → State → Nat → State → Prop) :
    Schedule → State → Nat → State → Prop
  | skip (s : State) : Executes step .skip s 0 s
  | call {op s t s'} : step op s t s' → Executes step (.call op) s t s'
  | seq {p q s u s' t₁ t₂} : Executes step p s t₁ u → Executes step q u t₂ s' →
      Executes step (.seq p q) s (t₁ + t₂) s'
  | repeat_zero (p : Schedule) (s : State) : Executes step (.repeat 0 p) s 0 s
  | repeat_succ {n p s u s' t₁ t₂} : Executes step p s t₁ u →
      Executes step (.repeat n p) u t₂ s' →
      Executes step (.repeat (n + 1) p) s (t₁ + t₂) s'
  | branch_left {p q s s' t} : Executes step p s t s' →
      Executes step (.branch p q) s t s'
  | branch_right {p q s s' t} : Executes step q s t s' →
      Executes step (.branch p q) s t s'

/-- A genuine execution bound composed from VERIFIED primitive/constructor
clocks. The hypotheses are operational, not desired cryptographic conclusions. -/
theorem Executes.time_le {State : Type*}
    {step : Operation → State → Nat → State → Prop} (clock : Operation → Nat)
    (hclock : ∀ op s t s', step op s t s' → t ≤ clock op)
    {p : Schedule} {s s' : State} {t : Nat} (h : Executes step p s t s') :
    t ≤ p.cost clock := by
  induction h with
  | skip => rfl
  | call h => exact hclock _ _ _ _ h
  | seq h₁ h₂ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | repeat_zero => simp [cost]
  | repeat_succ h₁ h₂ ih₁ ih₂ =>
    simp only [cost, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add ih₁ ih₂).trans_eq (Nat.add_comm _ _)
  | branch_left h ih => exact ih.trans (Nat.le_max_left _ _)
  | branch_right h ih => exact ih.trans (Nat.le_max_right _ _)

theorem cost_le_steps_mul (p : Schedule) (clock : Operation → Nat) (B : Nat)
    (hclock : ∀ op, clock op ≤ B) : p.cost clock ≤ p.steps * B := by
  induction p with
  | skip => simp [cost, steps]
  | call op => simpa [cost, steps] using hclock op
  | seq p q hp hq =>
    simpa only [cost, steps, Nat.add_mul] using Nat.add_le_add hp hq
  | «repeat» n p hp =>
    simpa only [cost, steps, Nat.mul_assoc] using Nat.mul_le_mul_left n hp
  | branch p q hp hq =>
    change max _ _ ≤ max p.steps q.steps * B
    exact max_le (hp.trans (Nat.mul_le_mul_right B (Nat.le_max_left _ _)))
      (hq.trans (Nat.mul_le_mul_right B (Nat.le_max_right _ _)))

/-- Classical nonuniform advice is charged separately rather than omitted. -/
def advisedClock (p : Schedule) (clock : Operation → Nat) (adviceBits : Nat) : Nat :=
  adviceBits + p.cost clock

end Schedule

/-- All four stages are paid for on EVERY baseline/probe/filler encryption. -/
def keSchedule : Schedule :=
  .seq (.call .keConstruction) (.seq (.call .onlineGCIO)
    (.seq (.call .keOuterSend) (.call .keFormat)))

/-- For an actual coordinate there are `payload-1` filler encryptions; for a
padded menu coordinate there are `payload`. The challenge itself is external. -/
def fillerSchedule (payload : Nat) : Schedule :=
  .branch (.repeat (payload - 1) keSchedule) (.repeat payload keSchedule)

/-- The complete decoder oracle: both M/ECC payloads, the actual filler KE
calls, fresh quantum preparation, evaluation, and menu/orientation formatting. -/
def oracleSchedule (payload innerRepetitions : Nat) : Schedule :=
  .seq (.repeat (2 * innerRepetitions) (.call .encM))
    (.seq (fillerSchedule payload) (.seq (.call .decoderPrep)
      (.seq (.call .decoderEval) (.call .oracleFormat))))

def querySchedule (payload innerRepetitions : Nat) : Schedule :=
  .seq keSchedule (oracleSchedule payload innerRepetitions)

/-- The exact two-baseline-plus-witness-probe product used by
`PublicExtraction.run`, before flattening its cost to Q_E. -/
def batchSchedule (N payload witness innerRepetitions : Nat) (a0 : ℚ) : Schedule :=
  .repeat (witness + 2)
    (.repeat (PublicExtraction.samplesPerQuery payload witness a0 (N + 2))
      (querySchedule payload innerRepetitions))

/-- Flattening the accounting does not change the original sample schedule. -/
theorem batchSchedule_cost (clock : Operation → Nat)
    (N payload witness innerRepetitions : Nat) (a0 : ℚ) :
    (batchSchedule N payload witness innerRepetitions a0).cost clock =
      queryCount N payload witness a0 * (querySchedule payload innerRepetitions).cost clock := by
  simp only [batchSchedule, Schedule.cost, queryCount, sampleCount, Nat.mul_assoc]

/-- The actual finite product has precisely Q_E Bernoulli coordinates. -/
theorem sample_product_card (N payload witness : Nat) (a0 : ℚ) :
    Fintype.card (Fin (witness + 2) ×
      Fin (PublicExtraction.samplesPerQuery payload witness a0 (N + 2))) =
      queryCount N payload witness a0 := by
  simp [queryCount, sampleCount]

/-- One actual H call, outside all query and sample loops. Input/statement
parsing, counting, R_KE, Ext, and the final original-source check are charged. -/
def trialSchedule (payload witness innerRepetitions queries : Nat) : Schedule :=
  .seq (.call .inputParsing) (.seq (.call .isolationMask)
    (.seq (.call .sourceConstruction) (.seq (.call .sourceIO)
    (.seq (.call .comp) (.seq (.call .mKeyGen)
    (.seq (.repeat witness (.call .outerFirst)) (.seq (.call .attackH)
    (.seq (.repeat queries (querySchedule payload innerRepetitions))
    (.seq (.call .countArithmetic) (.seq (.call .relationParsing)
    (.seq (.call .relationVerify) (.seq (.call .ext)
    (.seq (.call .finalVerify) (.call .finalFormat))))))))))))))

def wrapperSchedule (payload witness innerRepetitions queries repetitions : Nat) : Schedule :=
  .repeat repetitions (trialSchedule payload witness innerRepetitions queries)

def keClock (clock : Operation → Nat) : Nat :=
  clock .keConstruction + clock .onlineGCIO + clock .keOuterSend + clock .keFormat

def oracleClock (clock : Operation → Nat) (payload innerRepetitions : Nat) : Nat :=
  2 * innerRepetitions * clock .encM + payload * keClock clock +
    clock .decoderPrep + clock .decoderEval + clock .oracleFormat

def trialClock (clock : Operation → Nat) (payload witness innerRepetitions queries : Nat) : Nat :=
  clock .inputParsing + clock .isolationMask + clock .sourceConstruction + clock .sourceIO +
    clock .comp + clock .mKeyGen + witness * clock .outerFirst + clock .attackH +
    queries * (keClock clock + oracleClock clock payload innerRepetitions) +
    clock .countArithmetic + clock .relationParsing + clock .relationVerify +
    clock .ext + clock .finalVerify + clock .finalFormat

@[simp] theorem keSchedule_cost (clock : Operation → Nat) :
    keSchedule.cost clock = keClock clock := by simp [keSchedule, Schedule.cost, keClock, Nat.add_assoc]

@[simp] theorem fillerSchedule_cost (clock : Operation → Nat) (payload : Nat) :
    (fillerSchedule payload).cost clock = payload * keClock clock := by
  simp only [fillerSchedule, Schedule.cost, keSchedule_cost]
  exact max_eq_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

@[simp] theorem oracleSchedule_cost (clock : Operation → Nat) (payload innerRepetitions : Nat) :
    (oracleSchedule payload innerRepetitions).cost clock = oracleClock clock payload innerRepetitions := by
  simp [oracleSchedule, Schedule.cost, oracleClock, Nat.add_assoc]

@[simp] theorem trialSchedule_cost (clock : Operation → Nat)
    (payload witness innerRepetitions queries : Nat) :
    (trialSchedule payload witness innerRepetitions queries).cost clock =
      trialClock clock payload witness innerRepetitions queries := by
  simp [trialSchedule, Schedule.cost, querySchedule, trialClock, Nat.add_assoc]

/-- Exactly the §9.5 full bound, with its parsing and constructor work expanded. -/
theorem wrapperSchedule_cost (clock : Operation → Nat)
    (payload witness innerRepetitions queries repetitions : Nat) :
    (wrapperSchedule payload witness innerRepetitions queries repetitions).cost clock =
      repetitions * trialClock clock payload witness innerRepetitions queries := by
  simp [wrapperSchedule, Schedule.cost]

@[simp] theorem trialSchedule_attackH (payload witness innerRepetitions queries : Nat) :
    (trialSchedule payload witness innerRepetitions queries).calls .attackH = 1 := by
  simp [Schedule.calls, trialSchedule_cost, trialClock, keClock, oracleClock]

@[simp] theorem trialSchedule_onlineGCIO (payload witness innerRepetitions queries : Nat) :
    (trialSchedule payload witness innerRepetitions queries).calls .onlineGCIO =
      queries * (1 + payload) := by
  simp [Schedule.calls, trialSchedule_cost, trialClock, keClock, oracleClock]

@[simp] theorem trialSchedule_outerFirst (payload witness innerRepetitions queries : Nat) :
    (trialSchedule payload witness innerRepetitions queries).calls .outerFirst = witness := by
  simp [Schedule.calls, trialSchedule_cost, trialClock, keClock, oracleClock]

@[simp] theorem trialSchedule_decoderPrep (payload witness innerRepetitions queries : Nat) :
    (trialSchedule payload witness innerRepetitions queries).calls .decoderPrep = queries := by
  simp [Schedule.calls, trialSchedule_cost, trialClock, keClock, oracleClock]

@[simp] theorem trialSchedule_encM (payload witness innerRepetitions queries : Nat) :
    (trialSchedule payload witness innerRepetitions queries).calls .encM =
      queries * (2 * innerRepetitions) := by
  simp [Schedule.calls, trialSchedule_cost, trialClock, keClock, oracleClock]

/-- Number of executed filler calls in the direct oracle's independent kernel.
The inserted coordinate executes `pure challenge`, not an encryption. -/
def directFillerCalls (payload slot : Nat) : Nat :=
  ((Finset.univ : Finset (Fin payload)).filter (fun i => i.val ≠ slot)).card

theorem directFillerCalls_actual (payload slot : Nat) (h : slot < payload) :
    directFillerCalls payload slot = payload - 1 := by
  let i : Fin payload := ⟨slot, h⟩
  have heq : ((Finset.univ : Finset (Fin payload)).filter (fun j => j.val ≠ slot)) =
      Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact not_congr (by simp [i, Fin.ext_iff])
  rw [directFillerCalls, heq, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

theorem directFillerCalls_dummy (payload slot : Nat) (h : payload ≤ slot) :
    directFillerCalls payload slot = payload := by
  unfold directFillerCalls
  have heq : ((Finset.univ : Finset (Fin payload)).filter (fun i => i.val ≠ slot)) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi := i.isLt
    simp [show i.val ≠ slot by omega]
  rw [heq]
  simp

theorem directFillerCalls_le (payload slot : Nat) : directFillerCalls payload slot ≤ payload := by
  by_cases h : slot < payload
  · rw [directFillerCalls_actual payload slot h]; omega
  · rw [directFillerCalls_dummy payload slot (by omega)]

/-- A bound on the actual trace requires the operational subroutine proofs.
This is the exact place where constructor runtimes and primitive realizers enter. -/
theorem wrapper_execution_time_le {State : Type*}
    (step : Operation → State → Nat → State → Prop) (clock : Operation → Nat)
    (hclock : ∀ op s t s', step op s t s' → t ≤ clock op)
    (payload witness innerRepetitions queries repetitions : Nat)
    (s s' : State) (t : Nat)
    (hrun : Schedule.Executes step
      (wrapperSchedule payload witness innerRepetitions queries repetitions) s t s') :
    t ≤ repetitions * trialClock clock payload witness innerRepetitions queries := by
  simpa only [wrapperSchedule_cost] using hrun.time_le clock hclock

/-- Every primitive and every deterministic formatting/constructor stage is
present in this uniform subroutine envelope. -/
def allSubroutineClocks (clock : Operation → Nat) : Nat := ∑ op, clock op

theorem subroutineClock_le_all (clock : Operation → Nat) (op : Operation) :
    clock op ≤ allSubroutineClocks clock := by
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ op)

theorem polynomiallyBounded_finset_sum {I : Type*} (s : Finset I)
    (f : I → Nat → Nat) (hf : ∀ i ∈ s, PolynomiallyBounded (f i)) :
    PolynomiallyBounded (fun N => ∑ i ∈ s, f i N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomiallyBounded_const 0
  | @insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using polynomiallyBounded_add hi' hs

/-- Finitely many individually certified subroutine clocks have one common
fixed polynomial bound; no uniformity assumption is silently added here. -/
theorem allSubroutineClocks_polynomiallyBounded (clock : Nat → Operation → Nat)
    (hc : ∀ op, PolynomiallyBounded (fun N => clock N op)) :
    PolynomiallyBounded (fun N => allSubroutineClocks (clock N)) := by
  exact polynomiallyBounded_finset_sum Finset.univ (fun op N => clock N op) (fun op _ => hc op)

/-- Worst-path operation count. Parsing, counting, construction, all fresh
quantum preparation, and both relation checks remain visible. -/
theorem trialSchedule_steps (payload witness innerRepetitions queries : Nat) :
    (trialSchedule payload witness innerRepetitions queries).steps =
      13 + witness + queries * (7 + 2 * innerRepetitions + 4 * payload) := by
  unfold Schedule.steps
  rw [trialSchedule_cost]
  simp only [trialClock, keClock, oracleClock]
  ring

theorem wrapperSchedule_steps (payload witness innerRepetitions queries repetitions : Nat) :
    (wrapperSchedule payload witness innerRepetitions queries repetitions).steps =
      repetitions * (13 + witness + queries * (7 + 2 * innerRepetitions + 4 * payload)) := by
  change repetitions * (trialSchedule payload witness innerRepetitions queries).steps = _
  rw [trialSchedule_steps]

theorem wrapperSchedule_full_clock_le (clock : Operation → Nat)
    (payload witness innerRepetitions queries repetitions : Nat) :
    (wrapperSchedule payload witness innerRepetitions queries repetitions).cost clock ≤
      repetitions * (13 + witness + queries * (7 + 2 * innerRepetitions + 4 * payload)) *
        allSubroutineClocks clock := by
  simpa only [wrapperSchedule_steps] using
    (wrapperSchedule payload witness innerRepetitions queries repetitions).cost_le_steps_mul
      clock (allSubroutineClocks clock) (subroutineClock_le_all clock)

/-- Closure for the ENTIRE original wrapper, from independently supplied
operational subroutine clocks, rather than a polynomial-cost label on a law. -/
theorem wrapperSchedule_clock_polynomiallyBounded
    (clock : Nat → Operation → Nat) (payload witness innerRepetitions queries repetitions : Nat → Nat)
    (hc : ∀ op, PolynomiallyBounded (fun N => clock N op))
    (hp : PolynomiallyBounded payload) (hw : PolynomiallyBounded witness)
    (hm : PolynomiallyBounded innerRepetitions) (hq : PolynomiallyBounded queries)
    (hr : PolynomiallyBounded repetitions) :
    PolynomiallyBounded (fun N =>
      (wrapperSchedule (payload N) (witness N) (innerRepetitions N) (queries N) (repetitions N)).cost
        (clock N)) := by
  have hsteps : PolynomiallyBounded (fun N =>
      repetitions N * (13 + witness N + queries N * (7 + 2 * innerRepetitions N + 4 * payload N))) :=
    polynomiallyBounded_mul hr
      (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 13) hw)
        (polynomiallyBounded_mul hq
          (polynomiallyBounded_add
            (polynomiallyBounded_add (polynomiallyBounded_const 7)
              (polynomiallyBounded_mul (polynomiallyBounded_const 2) hm))
            (polynomiallyBounded_mul (polynomiallyBounded_const 4) hp))))
  exact polynomiallyBounded_of_le
    (polynomiallyBounded_mul hsteps (allSubroutineClocks_polynomiallyBounded clock hc))
    (fun N => wrapperSchedule_full_clock_le (clock N) _ _ _ _ _)

/-- Use the original exact sampling and repetition ceilings, with fixed inverse
polynomial thresholds. All coefficients are independent of the chosen source. -/
theorem original_wrapper_clock_polynomiallyBounded
    (clock : Nat → Operation → Nat) (payload witness innerRepetitions ell : Nat → Nat)
    (Ca da Ce de : Nat) (hCa : 0 < Ca) (hCe : 0 < Ce)
    (hc : ∀ op, PolynomiallyBounded (fun N => clock N op))
    (hp : PolynomiallyBounded payload) (hw : PolynomiallyBounded witness)
    (hm : PolynomiallyBounded innerRepetitions) (hl : PolynomiallyBounded ell) :
    PolynomiallyBounded (fun N =>
      (wrapperSchedule (payload N) (witness N) (innerRepetitions N)
        (queryCount N (payload N) (witness N) (inverseThreshold Ca da N))
        (FiniteMain.Algorithms.repetitionCount (ell N) (inverseThreshold Ce de N))).cost
        (clock N)) :=
  wrapperSchedule_clock_polynomiallyBounded clock payload witness innerRepetitions _ _
    hc hp hw hm (queryCount_polynomiallyBounded payload witness Ca da hCa hp hw)
      (repetitionCount_polynomiallyBounded ell Ce de hCe hl)

/-- A fixed classical advice string can encode the worst source/context at
each index. Its length and reading cost must also have a verified bound. -/
theorem wrapper_advice_clock_polynomiallyBounded
    (schedule : Nat → Schedule) (clock : Nat → Operation → Nat) (adviceBits : Nat → Nat)
    (hclock : PolynomiallyBounded (fun N => (schedule N).cost (clock N)))
    (hadvice : PolynomiallyBounded adviceBits) :
    PolynomiallyBounded (fun N => (schedule N).advisedClock (clock N) (adviceBits N)) :=
  polynomiallyBounded_add hadvice hclock

/-- Nested primitive tests may first reconstruct an outer source/public
context at a polynomially larger index. Composition explicitly pays for it. -/
theorem role_reindexed_clock_polynomiallyBounded (clock role : Nat → Nat)
    (hclock : PolynomiallyBounded clock) (hrole : PolynomiallyBounded role) :
    PolynomiallyBounded (fun N => clock (role N)) :=
  polynomiallyBounded_comp hclock hrole

/-- A semantic kernel remains outside this certificate until a genuine
execution refines it. Gate-count/output-size certificates alone cannot supply
`hclock` or `hrun` in the operational theorem below. -/
theorem polynomial_execution_clock {State : Type*}
    (step : Nat → Operation → State → Nat → State → Prop)
    (clock : Nat → Operation → Nat) (schedule : Nat → Schedule) (actualTime : Nat → Nat)
    (hclock : ∀ N op s t s', step N op s t s' → t ≤ clock N op)
    (hrun : ∀ N, ∃ s s', Schedule.Executes (step N) (schedule N) s (actualTime N) s')
    (hpoly : PolynomiallyBounded (fun N => (schedule N).cost (clock N))) :
    PolynomiallyBounded actualTime := by
  apply polynomiallyBounded_of_le hpoly
  intro N
  obtain ⟨s, s', h⟩ := hrun N
  exact h.time_le (clock N) (hclock N)

end NuSeal.WrapperResources
