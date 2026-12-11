import Theoretical.Hierarchy.H2.H2HadamardAverage

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks WeakList

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {w n : Nat} (B : PolynomialSATBatchDecision)

private theorem fold_inner {I : Type} (s : Finset I) (f : I → Bool) :
    s.fold xor false f = decide ((∑ i ∈ s, if f i then 1 else 0) % 2 = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s ne ih =>
    rw [Finset.fold_insert ne, Finset.sum_insert ne, ih]
    generalize (∑ j ∈ s, if f j then 1 else 0) = k
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> cases e : f i <;>
      simp [Nat.add_mod, h]

theorem inner_eq (r x : Transcript w) : boolInner r x = xorDot r x :=
  fold_inner _ _

/-- A single existential test. A mask above the threshold accepts
either sign. At equality the program must predict the selected sign. -/
def verify (q : BoundedWord w) (r : Transcript w) (a : Transcript (Parallel.seedBits B w))
    (t : Nat) (s : Bool) (m : Transcript w) (v : Transcript (Parallel.answers B w))
    (y : Parallel.Proof B w) :=
  Parallel.certify B q r a t v y &&
    (decide (t < countBits v) || (xorDot m (Parallel.post B q r a v) == s))

theorem verify_timed {X : Type} {src : X → List Bool} {W t : X → Nat}
    (hw : Counts src W) (q : ∀ i, BoundedWord (W i)) (hq : Writes src (fun i => (q i).val))
    (r : ∀ i, Transcript (W i)) (hr : Writes src (fun i => List.ofFn (r i)))
    (a : ∀ i, Transcript (Parallel.seedBits B (W i))) (ha : Writes src (fun i => List.ofFn (a i)))
    (ht : Counts src t) {s : X → Bool} (hs : Tests src s)
    (m : ∀ i, Transcript (W i)) (hm : Writes src (fun i => List.ofFn (m i)))
    (v : ∀ i, Transcript (Parallel.answers B (W i))) (hv : Writes src (fun i => List.ofFn (v i)))
    (y : ∀ i, Parallel.Proof B (W i)) (hy : Writes src (fun i => List.ofFn (y i))) :
    Tests src (fun i => verify B (q i) (r i) (a i) (t i) (s i) (m i) (v i) (y i)) := by
  let k (z) := Parallel.answers B (W z)
  have cert := Parallel.certify_writer B hw q hq r hr a ha ht v hv y hy
  have rep := Parallel.post_writer B hw q hq r hr a ha v hv
  have dot := H2Lowness.ParityFilter.Probe.Sampler.dot_timed hw m _ hm rep
  have count := Counts.bits (Parallel.clocks B hw).2 v
    (Tests.digit (hv.row k) (fun z => z.2) (Counts.column src k))
  exact cert.and ((ht.lt count).or (dot.beq hs))

variable (A : PolynomialSATBatchDecision)

abbrev levels (n : Nat) := Parallel.answers B (W A n) + 1
abbrev Choice (n : Nat) := Fin (levels B A n) × Bool

def asks (a : Parallel.Seed A B n) (c : Choice B A n)
    (z : Index A n) (m : Assignment A n) : Prop :=
  ∃ v y, verify B (Parallel.word A z) (Parallel.order A z) a c.1.val c.2 m v y = true

theorem asks_iff (a : Parallel.Seed A B n) (c : Choice B A n)
    (z : Index A n) (m : Assignment A n) :
    asks B A a c z m ↔ c.1 < Parallel.rank A B a z ∨
      (c.1 = Parallel.rank A B a z ∧ boolInner m (target A B a z) = c.2) := by
  rw [inner_eq]
  let v₀ := Parallel.repliesAt A B a z
  simp only [asks, verify, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨v, y, cert, test⟩
    refine or_iff_not_imp_left.mpr fun ge => ?_
    have h : countBits v₀ ≤ c.1.val := not_lt.mp ge
    obtain ⟨le, safe⟩ := (Parallel.certify_iff _ _ _ _ _ _ _).mp cert
    have uniq := Parallel.unique_mask A B a z v y
      ((Parallel.certify_iff _ _ _ _ _ _ _).mpr ⟨h.trans le, safe⟩)
    subst v
    exact ⟨Fin.ext (Nat.le_antisymm le h), test.resolve_left (not_lt.mpr h)⟩
  · intro h
    obtain ⟨y, p⟩ := Parallel.supply A B a z
    have le : c.1.val ≤ countBits v₀ := h.elim (fun l => l.le) (fun e => e.1.le)
    exact ⟨v₀, y, (Parallel.certify_iff _ _ _ _ _ _ _).mpr
      ⟨le, ((Parallel.certify_iff _ _ _ _ _ _ _).mp p).2⟩, h.imp id And.right⟩

/-- This prediction still requires an NP answer. The deterministic
part outputs the selected bit on YES and its complement on NO. -/
def withAnswer (a : Parallel.Seed A B n) (c : Choice B A n)
    (z : Index A n) (m : Assignment A n) : Bool := by
  classical
  exact if asks B A a c z m then c.2 else !c.2


private theorem balanced {l : Nat} (r : Fin l) (b : Bool)
    (f : Fin l × Bool → Bool)
    (spec : ∀ t s, f (t,s) = if t < r ∨ (t = r ∧ b = s) then s else !s) :
    eventCount (Fin l × Bool) (fun c => f c = b) = l + 1 := by
  classical
  have at_t (t : Fin l) : eventCount Bool (fun s => f (t,s) = b) =
      1 + if t = r then 1 else 0 := by
    rw [eventCount, Finset.card_filter, Fintype.sum_bool]
    rcases lt_trichotomy t r with h | h | h
    · cases b <;> simp [spec, h, h.ne]
    · subst t
      cases b <;> simp [spec]
    · cases b <;> simp [spec, h.not_gt, h.ne']
  rw [eventCount_pair]
  simp only [at_t, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem successes (a : Parallel.Seed A B n) (z : Index A n) (m : Assignment A n) :
    eventCount (Choice B A n) (fun c =>
      withAnswer B A a c z m = boolInner m (target A B a z)) = levels B A n + 1 := by
  refine balanced (Parallel.rank A B a z) _ (fun c => withAnswer B A a c z m) ?_
  intro t s
  simp only [withAnswer, asks_iff]

def hits {I : Type} [Fintype I] (R : I → Prop) (x : I → Transcript w)
    (f : I → Transcript w → Bool) :=
  eventCount (I × Transcript w) (fun v => R v.1 ∧ f v.1 v.2 = boolInner v.2 (x v.1))

private theorem add_hits {I C : Type} [Fintype I] [Fintype C] (R : I → Prop) (x : I → Transcript w)
    (f : C → I → Transcript w → Bool) (k : Nat)
    (count : ∀ z m, eventCount C (fun c => f c z m = boolInner m (x z)) = k) :
    (∑ c, hits R x (f c)) = k * (eventCount _ R * Fintype.card (Transcript w)) := by
  classical
  let H (v : C × (I × Transcript w)) := R v.2.1 ∧ f v.1 v.2.1 v.2.2 = boolInner v.2.2 (x v.2.1)
  change (∑ c, eventCount _ (fun z => H (c,z))) = _
  rw [← eventCount_pair H, ← eventCount_equiv (Equiv.prodComm _ _) H, eventCount_pair,
    Fintype.sum_prod_type]
  conv_rhs => rw [eventCount, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : R i
  · simp [H, h, count, mul_comm]
  simp [H, h, eventCount]

/-- For every mask, exactly one level predicts correctly in both
orientations. Each remaining level has one correct orientation. -/
theorem total_hits (a : Parallel.Seed A B n) (R : Index A n → Prop) :
    (∑ c, hits R (target A B a) (withAnswer B A a c)) =
      (levels B A n + 1) * (eventCount _ R * Fintype.card (Assignment A n)) :=
  add_hits _ _ _ _ (successes B A a)

theorem best (a : Parallel.Seed A B n) (R : Index A n → Prop) :
    ∃ c, advantage R (levels B A n) (withAnswer B A a c) (target A B a) := by
  let H c := hits R (target A B a) (withAnswer B A a c)
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ H Finset.univ_nonempty
  refine ⟨c, ?_⟩
  change _ ≤ _ * H c
  rw [← total_hits B A a R]
  exact (Finset.sum_le_sum fun j hj => hc j hj).trans_eq (by simp [Choice, mul_comm])

theorem parity_single_test (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (A B : PolynomialSATBatchDecision) (D : Polynomial Nat), Accurate A ∧
      ∀ n, levels B A n ≤ D.eval n ∧ ∃ a : Parallel.Seed A B n, Parallel.good A B a ∧
        (∀ z, (∃ y, valid A z y) → valid A z (target A B a z)) ∧
        ∀ R, ∃ c, advantage R (levels B A n) (withAnswer B A a c) (target A B a) := by
  obtain ⟨C, E, acc, ready⟩ := Parallel.parity_pattern_rate h
  have hn := (Writes.input (id : List Bool → List Bool)).length
  have ha := (Parallel.clocks E (width_writer C (limit_writer hn))).2
  obtain ⟨D, fit⟩ := unary_bound (f := fun n => levels E C n) (ha.add (Counts.constant _ 1))
  refine ⟨C, E, D, acc, fun n => ?_⟩
  obtain ⟨a, good, _⟩ := ready n
  exact ⟨fit n, a, good, target_valid C E good, best E C a⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard
