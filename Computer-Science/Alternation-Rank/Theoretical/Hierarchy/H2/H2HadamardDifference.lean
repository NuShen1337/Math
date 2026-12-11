import Theoretical.Hierarchy.H2.H2HadamardThreshold

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks WeakList

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {w l n : Nat}

/-- 1 means no difference, 2 singles out the true bit, and 0
singles out the false bit. Only the change of the answer matters. -/
def signal (f : Bool → Bool) : Nat :=
  if f false = f true then 1 else if f true then 2 else 0

def distance (f g : Bool → Bool) : Nat :=
  (signal f - signal g) + (signal g - signal f)

def replies (f : Bool → Bool) (s : Bool) := (!s) ^^ f s

private theorem score_bound (f g : Bool → Bool) (b : Bool) :
    eventCount _ (fun s => replies f s = b) ≤
      eventCount _ (fun s => replies g s = b) + distance f g := by
  classical
  rw [eventCount, Finset.card_filter, Fintype.sum_bool, eventCount, Finset.card_filter,
    Fintype.sum_bool]
  simp only [distance, signal, replies]
  rcases Bool.eq_false_or_eq_true (f false) with a|a <;>
    rcases Bool.eq_false_or_eq_true (f true) with c|c <;>
    rcases Bool.eq_false_or_eq_true (g false) with d|d <;>
    rcases Bool.eq_false_or_eq_true (g true) with e|e <;> cases b <;> simp [a,c,d,e]

variable {I : Type} [Fintype I]

abbrev Answers (I : Type) (w l : Nat) := Fin l × Bool → I → Transcript w → Bool

def paired (g : Answers I w l) (c : Fin l × Bool) (z : I) (r : Transcript w) :=
  replies (fun s => g (c.1,s) z r) c.2

def loss (R : I → Prop) (f g : Answers I w l) : Nat := by
  classical
  exact ∑ t : Fin l, ∑ z, if R z then
    ∑ r, distance (fun s => f (t,s) z r) (fun s => g (t,s) z r) else 0

private theorem interchange (R : I → Prop) (x : I → Transcript w) (f : Answers I w l)
    (t : Fin l) [DecidablePred R] :
    (∑ s, hits R x (paired f (t,s))) =
      ∑ z, if R z then ∑ r, eventCount Bool (fun s =>
        replies (fun b => f (t,b) z r) s = boolInner r (x z)) else 0 := by
  classical
  let H (v : Bool × (I × Transcript w)) :=
    R v.2.1 ∧ paired f (t,v.1) v.2.1 v.2.2 = boolInner v.2.2 (x v.2.1)
  change (∑ s, eventCount _ (fun z => H (s,z))) = _
  rw [← eventCount_pair H, ← eventCount_equiv (Equiv.prodComm _ _) H, eventCount_pair,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases ok : R z
  · simp [H, ok, paired]
  simp [H, ok, eventCount]

theorem change_bound (R : I → Prop) (x : I → Transcript w) (f g : Answers I w l) :
    (∑ c, hits R x (paired f c)) ≤ (∑ c, hits R x (paired g c)) + loss R f g := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, loss, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [interchange, interchange, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : R z
  · simp only [h, ite_true, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => score_bound _ _ _
  simp [h]

variable (B A : PolynomialSATBatchDecision)

def oracle (a : Parallel.Seed A B n) : Answers (Index A n) (W A n) (levels B A n) := by
  classical
  exact fun c z m => decide (asks B A a c z m)

theorem paired_oracle (a : Parallel.Seed A B n) :
    paired (oracle B A a) = withAnswer B A a := by
  funext c z r
  by_cases ask : asks B A a c z r <;> simp [paired, replies, oracle, withAnswer, ask]

private theorem exact_loss (a : Parallel.Seed A B n)
    (g : Answers (Index A n) (W A n) (levels B A n))
    (same : ∀ t z r, g (t,false) z r = g (t,true) z r)
    (z : Index A n) (r : Assignment A n) :
    (∑ t, distance (fun s => oracle B A a (t,s) z r) (fun s => g (t,s) z r)) = 1 := by
  let j := Parallel.rank A B a z
  calc
    _ = ∑ t, if t = j then 1 else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases lt_trichotomy t j with h|h|h
      · simp [distance, signal, same, oracle, asks_iff, ← show j = Parallel.rank A B a z from rfl, h, h.ne]
      · subst t
        cases eq : boolInner r (target A B a z) <;>
          simp [distance, signal, same, oracle, asks_iff, j, eq]
      · simp [distance, signal, same, oracle, asks_iff, ← show j = Parallel.rank A B a z from rfl, h.not_gt, h.ne']
    _ = _ := by simp

theorem no_difference (a : Parallel.Seed A B n)
    (R : Index A n → Prop)
    (g : Answers (Index A n) (W A n) (levels B A n))
    (same : ∀ t z r, g (t,false) z r = g (t,true) z r) :
    loss R (oracle B A a) g = eventCount _ R * Fintype.card (Assignment A n) := by
  classical
  rw [loss, Finset.sum_comm, eventCount, Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : R z
  · simp only [hz, ite_true, one_mul]
    rw [Finset.sum_comm]
    simp [exact_loss B A a g same z, Assignment, W]
  simp [hz]

/-- Errors shared by the two answers at a level carry no cost when
the correct answers also agree. At the actual rank, suppressing
the signal costs one and reversing it costs two. -/
theorem best_approximation (a : Parallel.Seed A B n) (R : Index A n → Prop)
    (g : Answers (Index A n) (W A n) (levels B A n)) {p : Nat}
    (small : levels B A n * (eventCount _ R * Fintype.card (Assignment A n)) +
      p * loss R (oracle B A a) g ≤ p * (eventCount _ R * Fintype.card (Assignment A n))) :
    ∃ c, advantage R p (paired g c) (target A B a) := by
  let H c := hits R (target A B a) (paired g c)
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ H Finset.univ_nonempty
  have upper : (∑ d, H d) ≤ 2 * levels B A n * H c :=
    (Finset.sum_le_sum fun d hd => hc d hd).trans_eq (by simp [mul_comm])
  have le := change_bound R (target A B a) (oracle B A a) g
  rw [paired_oracle, total_hits] at le
  have bound := Nat.mul_le_mul_left p (le.trans (Nat.add_le_add_right upper _))
  refine ⟨c, ?_⟩
  change (p + 1) * (eventCount _ R * Fintype.card (Assignment A n)) ≤ 2 * p * H c
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (Parallel.answers B (W A n)))
  change levels B A n * _ ≤ levels B A n * _
  linarith only [bound, small]

variable (P Q : Polynomial Nat) (M : Generator)

def simulated (u : Choice B A n → Transcript (P.eval n)) :
    Answers (Index A n) (W A n) (levels B A n) :=
  fun c => prediction A P M (u c)

theorem coverage_of_loss (a : Parallel.Seed A B n) (ha : Parallel.good A B a)
    (R : Index A n → Prop) (sat : ∀ z, R z → ∃ y, valid A z y)
    (u : Choice B A n → Transcript (P.eval n))
    (small : levels B A n * (eventCount _ R * Fintype.card (Assignment A n)) +
      strength Q n * loss R (oracle B A a) (simulated B A P M u) ≤
        strength Q n * (eventCount _ R * Fintype.card (Assignment A n))) :
    ∃ b : (decoder A P Q M).Key n, eventCount _ R ≤
      2 * strength Q n * eventCount _ (fun z => R z ∧ (decoder A P Q M).covers b z) := by
  obtain ⟨c, hc⟩ := best_approximation B A a R _ small
  exact progress A P Q M R ⟨!c.2, u c, target A B a,
    fun z hz => target_valid A B ha z (sat z hz), hc⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard
