import Theoretical.Hierarchy.H2.H2AffineSATAdvice

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {b : Nat}

variable (A : PolynomialSATBatchDecision) {n : Nat}

abbrev Tapes (n : Nat) := Fin (trials A n) → Sample A n
abbrev Tag (n : Nat) := Fin (trials A n * positions A n + 1)

def missed (pool : Pool A n b) (u : Sample A n) :=
  mask A (fun _ => true) u pool ≠ honest A (fun _ => true) u

theorem loss_bound (pool : Pool A n b) :
    loss A pool ≤ (degree n + 1) * eventCount _ (missed A pool) := by
  have one (j : Fin (degree n + 1)) : eventCount _ (miss A (fun _ => true) pool j) ≤
      eventCount _ (missed A pool) := by
    refine eventCount_mono fun u bad eq => bad ?_
    rw [eq]
  exact (Finset.sum_le_sum fun j _ => one j).trans_eq (by simp)

theorem any_bound {Ω : Type} [Fintype Ω] [Nonempty Ω] (k : Nat) (P : Ω → Prop) :
    eventCount (Fin k → Ω) (fun t => ∃ i, P (t i)) * Fintype.card Ω ≤
      k * eventCount _ P * Fintype.card (Fin k → Ω) := by
  have coord (i : Fin k) : eventCount (Fin k → Ω) (fun t => P (t i)) * Fintype.card Ω =
      eventCount _ P * Fintype.card (Fin k → Ω) := by
    let e : (Ω × ({j : Fin k // j ≠ i} → Ω)) ≃ (Fin k → Ω) :=
      ⟨fun p j => if h : j = i then p.1 else p.2 ⟨j,h⟩, fun t => (t i, fun j => t j),
        fun ⟨a, f⟩ => Prod.ext (by simp) (funext fun ⟨j,h⟩ => by simp [h]),
        fun t => funext fun j => by by_cases h : j = i <;> simp [h]⟩
    rw [← eventCount_equiv e, ← Fintype.card_congr e, eventCount_pair, Fintype.card_prod]
    classical
    let Y := {j : Fin k // j ≠ i} → Ω
    have inner (x : Ω) : eventCount Y (fun y => P (e (x,y) i)) =
        (if P x then 1 else 0) * Fintype.card Y := by
      by_cases h : P x <;> simp [eventCount, e, h]
    have sumEq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => inner x)
    rw [sumEq]
    rw [← Finset.sum_mul]
    have eq : eventCount Ω P = ∑ x, if P x then 1 else 0 := by simp [eventCount]
    rw [eq]
    unfold Y
    ring
  refine (Nat.mul_le_mul_right _ (eventCount_union_fin (fun i (t : Fin k → Ω) => P (t i)))).trans ?_
  rw [Finset.sum_mul]
  simp_rw [coord]
  simp [mul_assoc]

/-- On a complete mask the responding algorithm attains every threshold
attainable by any certificate, provided the row votes for the true bit. -/
theorem dominates (pool : Pool A n b) (r : Tapes A n) (x : Transcript n) (t : Tag A n)
    (cover : ∀ i, mask A x (r i) pool = honest A x (r i))
    (good : ¬ fails A pool x r) (pass : ∃ g ev, check A n x (r, t) g ev = true) :
    check A n x (r, t) (wordCircuitParity (List.ofFn x)) (response A x (r, t) pool) = true := by
  apply (good_response A x pool (r, t) good).2.mpr
  obtain ⟨g, ⟨m, y⟩, ok⟩ := pass
  let Q := fun i k => paddedCircuit (width A (limit n)) (occurrence A n x (r i) k)
  let out := fun i => prediction A n x (r i)
  have sub := ((check_sat_certificate_iff Q out t.val g m).mp ⟨y, ok⟩).1
  have le : t.val ≤ countBits (fun j : Fin (trials A n * positions A n) =>
      m (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
    simp only [check, checkSATCertificates, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.2
  refine le.trans ?_
  rw [countBits, countBits, List.sum_ofFn, List.sum_ofFn]
  refine Finset.sum_le_sum fun j _ => ?_
  let ij : Fin (trials A n) × Fin (positions A n) := finProdFinEquiv.symm j
  have h : m ij.1 ij.2 = true → mask A x (r ij.1) pool ij.2 = true := by
    rw [cover]
    exact sub _ _
  change (if m ij.1 ij.2 then 1 else 0) ≤ if mask A x (r ij.1) pool ij.2 then 1 else 0
  by_cases hv : m ij.1 ij.2 = true
  · simp [hv, h hv]
  · simp [hv]

def supported (t : Tag A n) (r : Tapes A n) :=
  ∃ g ev, check A n (fun _ => true) (r, t) g ev = true

def wins (pool : Pool A n b) (t : Tag A n) (r : Tapes A n) :=
  let x : Transcript n := fun _ => true
  check A n x (r, t) (wordCircuitParity (List.ofFn x)) (response A x (r, t) pool) = true

/-- On the reference input, loss of acceptance has two causes. A vote
can fail, or some row can omit a satisfiable occurrence. -/
theorem search_bound (acc : Accurate A) (pool : Pool A n b) (t : Tag A n)
    (small : 4 * loss A pool ≤ Fintype.card (Sample A n)) :
    eventCount _ (supported A t) ≤ eventCount _ (wins A pool t) +
      eventCount _ (fun r => ∃ x, fails A pool x r) +
      eventCount (Tapes A n) (fun r => ∃ i, missed A pool (r i)) ∧
    3 * eventCount _ (fun r => ∃ x, fails A pool x r) ≤ Fintype.card (Tapes A n) := by
  classical
  refine ⟨?_, simultaneous A acc pool small⟩
  let bad := fun r => ∃ x, fails A pool x r
  let lost := fun r : Tapes A n => ∃ i, missed A pool (r i)
  have sub (r) (h : supported A t r) (hb : ¬ bad r) (hl : ¬ lost r) : wins A pool t r :=
    dominates A pool r (fun _ => true) t
      (fun i => Classical.byContradiction fun e => hl ⟨i, e⟩)
      (fun e => hb ⟨_, e⟩) h
  change _ ≤ _ + eventCount _ bad + eventCount _ lost
  simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases h : supported A t r
  · by_cases hb : bad r
    · simp [h, hb]; omega
    by_cases hl : lost r
    · simp [h, hl]
    simp [h, hb, hl, sub r h hb hl]
  · simp [h]

/-- A 2/3 threshold promise yields at least 1/6 success on actual tapes
if the reference bank misses at most one row in 6 times the trial count. -/
theorem search_success (acc : Accurate A) (pool : Pool A n b) (t : Tag A n)
    (high : 2 * Fintype.card (Tapes A n) ≤ 3 * eventCount _ (supported A t))
    (rare : 6 * (trials A n + degree n + 1) * eventCount _ (missed A pool) ≤
      Fintype.card (Sample A n)) :
    Fintype.card (Tapes A n) ≤ 6 * eventCount _ (wins A pool t) := by
  have mul (a d z N : Nat) (h : 6 * (a + d + 1) * z ≤ N) :
      4 * ((d + 1) * z) ≤ N ∧ 6 * (a * z) ≤ N := by
    constructor <;> nlinarith
  obtain ⟨h₁, h₂⟩ := mul _ _ _ _ rare
  have small := (Nat.mul_le_mul_left 4 (loss_bound A pool)).trans h₁
  obtain ⟨le, bd⟩ := search_bound A acc pool t small
  have miss : 6 * eventCount (Tapes A n) (fun r => ∃ i, missed A pool (r i)) ≤
      Fintype.card (Tapes A n) := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Sample A n))
    rw [mul_assoc, mul_comm (Fintype.card (Tapes A n))]
    refine (Nat.mul_le_mul_left _ (any_bound (trials A n) (missed A pool))).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h₂
  have arith (a b c d N : Nat) (h : 2 * N ≤ 3 * a) (e : a ≤ b + c + d)
      (f : 3 * c ≤ N) (g : 6 * d ≤ N) : N ≤ 6 * b := by omega
  exact arith _ _ _ _ _ high le bd miss

abbrev Index (n : Nat) := Sample A n × Fin (positions A n)
abbrev Assignment (n : Nat) := Transcript (width A (limit n))

def valid (z : Index A n) (y : Assignment A n) :=
  (paddedCircuit (width A (limit n)) (occurrence A n (fun _ => true) z.1 z.2)).eval y = true

def leftOver (pool : Pool A n b) (z : Index A n) :=
  (∃ y, valid A z y) ∧ ¬ ∃ i : Fin b, valid A z (readTable pool i)

theorem missed_le (pool : Pool A n b) :
    eventCount _ (missed A pool) ≤ eventCount _ (leftOver A pool) := by
  let bad := fun u k => leftOver A pool (u, k)
  have sub (u) (h : missed A pool u) : ∃ k, bad u k := by
    by_contra! no
    apply h
    funext k
    rw [Bool.eq_iff_iff, mask, honest, hit, decide_eq_true_eq, circuit_sat_bit_true]
    exact ⟨fun ⟨_, ok⟩ => ⟨_, ok⟩, fun yes => Classical.byContradiction fun notHit =>
      no k ⟨yes, notHit⟩⟩
  rw [eventCount_pair (leftOver A pool)]
  classical
  refine (eventCount_mono sub).trans ?_
  rw [eventCount, Finset.card_filter]
  refine Finset.sum_le_sum fun u _ => ?_
  split
  · rename_i h
    obtain ⟨k, hk⟩ := h
    unfold eventCount
    apply Finset.card_pos.mpr
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  · exact Nat.zero_le _

def scale (n : Nat) := 6 * (trials A n + degree n + 1)

/-- Progress required from one more assignment on the uncovered
reference queries. Only sets above the error budget need progress. -/
def overlap (n p : Nat) :=
  ∀ k (pool : Pool A n k),
    Fintype.card (Sample A n) < scale A n * eventCount _ (leftOver A pool) →
    ∃ y, eventCount _ (leftOver A pool) ≤
      p * eventCount _ (fun z => leftOver A pool z ∧ valid A z y)

private theorem extend_pool (pool : Pool A n b) (y : Assignment A n) :
    ∃ next : Pool A n (b + 1), eventCount _ (leftOver A next) +
      eventCount _ (fun z => leftOver A pool z ∧ valid A z y) =
        eventCount _ (leftOver A pool) := by
  classical
  obtain ⟨next, eq⟩ := H2Lowness.table_onto_bits (b+1) (width A (limit n))
    (Fin.cons y (readTable pool))
  refine ⟨next, ?_⟩
  have iff (z) : leftOver A next z ↔ leftOver A pool z ∧ ¬ valid A z y := by
    simp only [leftOver, eq, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    tauto
  simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : leftOver A pool z <;> by_cases hy : valid A z y <;> simp [iff, h, hy]

theorem build_pool {p : Nat} (prog : overlap A n p) (k : Nat)
    (large : p * scale A n * positions A n < k) :
    ∃ pool : Pool A n k,
      scale A n * eventCount _ (missed A pool) ≤ Fintype.card (Sample A n) := by
  let N := Fintype.card (Sample A n)
  let C := p * scale A n
  let q := positions A n
  have step (i : Nat) : ∃ pool : Pool A n i,
      scale A n * eventCount _ (leftOver A pool) ≤ N ∨
      i * N + C * eventCount _ (leftOver A pool) ≤ C * q * N := by
    induction i with
    | zero =>
      refine ⟨fun _ => false, Or.inr ?_⟩
      have bound := eventCount_le_card (leftOver A (n := n) (b := 0) (fun _ => false))
      rw [Fintype.card_prod, Fintype.card_fin] at bound
      rw [zero_mul, zero_add, mul_assoc C q N, mul_comm q N]
      exact Nat.mul_le_mul_left C bound
    | succ i ih =>
      obtain ⟨pool, ok⟩ := ih
      by_cases h : scale A n * eventCount _ (leftOver A pool) ≤ N
      · obtain ⟨next, he⟩ := extend_pool A pool (fun _ => false)
        exact ⟨next, Or.inl ((Nat.mul_le_mul_left _ (Nat.le.intro he)).trans h)⟩
      obtain ⟨y, hy⟩ := prog i pool (lt_of_not_ge h)
      obtain ⟨next, he⟩ := extend_pool A pool y
      have drop : N ≤ C * eventCount _ (fun z => leftOver A pool z ∧ valid A z y) := by
        unfold C
        rw [mul_comm p, mul_assoc]
        exact (le_of_not_ge h).trans (Nat.mul_le_mul_left _ hy)
      refine ⟨next, Or.inr ?_⟩
      have prev := ok.resolve_left h
      rw [← he, mul_add] at prev
      rw [Nat.succ_mul]
      omega
  obtain ⟨pool, h⟩ := step k
  refine ⟨pool, (Nat.mul_le_mul_left _ (missed_le A pool)).trans (h.resolve_right ?_)⟩
  have neg : C * q * N < k * N := Nat.mul_lt_mul_of_pos_right large Fintype.card_pos
  omega

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue BitOracleCount H2Lowness
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search
open RawParityWitnessVerifierTM

/-- One inverse-polynomial overlap bound supplies a polynomial bank,
simultaneously giving search success for all high raw thresholds and
the full collapse via deterministic advice. -/
theorem h2_of_assignment_overlap (h : InBPPNPBatch parityLanguage)
    (A : PolynomialSATBatchDecision) (acc : Accurate A)
    (P : Polynomial Nat) (progress : ∀ n, overlap A n (P.eval n)) :
    (∃ B : Polynomial Nat, ∀ n, ∃ pool : Pool A n (B.eval n), ∀ t,
      2 * Fintype.card (Tapes A n) ≤ 3 * eventCount _ (supported A t) →
        Fintype.card (Tapes A n) ≤ 6 * eventCount _ (wins A pool t)) ∧ H2Collapse := by
  have hn := (Writes.input (id : List Bool → List Bool)).length
  have hd := (parity_constraints_writer hn).degree
  have hs : Counts (id : List Bool → List Bool) (fun w => scale A w.length) :=
    (Counts.constant _ 6).mul (((copies_writer A hn).add hd).add (Counts.constant _ 1))
  obtain ⟨B, hb⟩ := unary_bound (f := fun n => P.eval n * scale A n * positions A n + 1)
    ((((hn.eval P).mul hs).mul (positions_writer A hn)).add (Counts.constant _ 1))
  choose pool bound using fun n => build_pool A (progress n) (B.eval n) (hb n)
  refine ⟨⟨B, fun n => ⟨pool n, fun t high => search_success A acc _ t high (bound n)⟩⟩, ?_⟩
  apply h2_of_reference_loss h A acc B
  intro n
  refine ⟨pool n, (Nat.mul_le_mul_left 4 (loss_bound A (pool n))).trans ?_⟩
  rw [← mul_assoc]
  have le : 4 * (degree n + 1) ≤ scale A n := by unfold scale; omega
  exact (Nat.mul_le_mul_right _ le).trans (bound n)

end NPOracle.H2Closure

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open LocalCert

/-- A shared random direction can produce perfectly correlated query
blocks with unique, different witnesses. The displayed point gives an
input-dependent witness on every tape. -/
theorem shared_direction_limit {F : Type} [Field F] [Fintype F] {n d w : Nat}
    (pack : (Fin n → F) ≃ Transcript w)
    (nodes : Fin d → F) (nz : ∀ j, nodes j ≠ 0) (x : Fin n → F) :
    ∃ Q : (Fin n → F) → Fin d → BooleanCircuit w,
      (∀ r j y, (Q r j).eval y = true ↔ y = pack (fun i => x i + nodes j * r i)) ∧
      (∀ j y, eventCount _ (fun r => (Q r j).eval y = true) = 1) ∧
      (∀ b (pool : Fin b → Transcript w) j,
        eventCount _ (fun r => ∃ i, (Q r j).eval (pool i) = true) ≤ b) ∧
      Fintype.card (Fin n → F) = 2 ^ w := by
  let point (j : Fin d) := (AffineSamples.linePoint x (nodes j) (nz j)).trans pack
  let Q (r : Fin n → F) (j : Fin d) := BooleanCircuit.ofFormula
    (.all fun i : Fin w => UnboundedFormula.agree (.input i) (.literal (point j r i)))
  have ok (r) (j) (y) : (Q r j).eval y = true ↔ y = point j r := by
    simp [Q, funext_iff]
  have count (j) (y) : eventCount _ (fun r => (Q r j).eval y = true) = 1 := by
    rw [← eventCount_equiv (point j).symm]
    simp only [ok, Equiv.apply_symm_apply, eventCount]
    refine Eq.trans (congrArg Finset.card ?_) (Finset.card_singleton y)
    ext r
    simp [eq_comm]
  refine ⟨Q, ok, count, ?_, by rw [Fintype.card_congr pack]; simp [Transcript]⟩
  intro b pool j
  refine (eventCount_union_fin (fun i r => (Q r j).eval (pool i) = true)).trans ?_
  simp [count]

end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open Polynomial BitOracleTime BitOracleCount RawSATBatch TodaExistential.Timed
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

/-- Failure of H2 forces large residual sets of satisfiable reference
queries on which every individual assignment has low coverage. -/
theorem parity_overlap_obstruction (h : InBPPNPBatch parityLanguage) (fail : ¬ H2Collapse) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∀ P : Polynomial Nat, ∃ (n b : Nat) (pool : Pool A n b),
        Fintype.card (Sample A n) < scale A n * eventCount _ (leftOver A pool) ∧
        ∀ y, P.eval n * eventCount _ (fun z => leftOver A pool z ∧ valid A z y) <
          eventCount _ (leftOver A pool) := by
  obtain ⟨A, acc, _⟩ := parity_advice h
  refine ⟨A, acc, ?_⟩
  intro P
  by_contra! no
  apply fail
  refine (h2_of_assignment_overlap h A acc P ?_).2
  intro n b pool large
  exact no n b pool large

end NPOracle.H2Closure
