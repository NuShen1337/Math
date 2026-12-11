import Theoretical.Hierarchy.H2.H2HadamardSearch
import Theoretical.Hierarchy.H2.H2BatchRank

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks WeakList

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {I : Type} [Fintype I] {w p : Nat}


/-- Accuracy is measured on the joint distribution of occurrences
and masks. The target may be chosen separately on each occurrence. -/
def advantage (R : I → Prop) (p : Nat) (f : I → Transcript w → Bool) (x : I → Transcript w) :=
  (p + 1) * (eventCount _ R * Fintype.card (Transcript w)) ≤
    2 * p * eventCount (I × Transcript w) (fun v => R v.1 ∧ f v.1 v.2 = boolInner v.2 (x v.1))

theorem many {R : I → Prop} {f : I → Transcript w → Bool} {x : I → Transcript w}
    (hp : 0 < p) (h : advantage R p f x) :
    eventCount _ R ≤ 2 * p * eventCount _ (fun i => R i ∧ bias (2 * p) (f i) (x i)) := by
  classical
  let K := Fintype.card (Transcript w)
  let C i := eventCount _ (fun r => f i r = boolInner r (x i))
  let T i := bias (2 * p) (f i) (x i)
  let hit := fun v : I × Transcript w => R v.1 ∧ f v.1 v.2 = boolInner v.2 (x v.1)
  have local_bound (i) : 4 * p * C i ≤ (2*p + 1) * K + 2*p*K * (if T i then 1 else 0) := by
    by_cases e : T i
    · have z : 4 * p * C i ≤ 4 * p * K := Nat.mul_le_mul_left _ (eventCount_le_card _)
      rw [ite_eq_left e]
      exact z.trans (by nlinarith)
    rw [ite_eq_right e, mul_zero, add_zero]
    have bad := mt (bias_iff (by positivity : 0 < 2*p) (f i) (x i)).mpr e
    rw [show 4 * p = 2 * (2 * p) by ring]
    exact le_of_not_ge bad
  have total : 4 * p * eventCount _ hit ≤
      (2*p + 1) * K * eventCount _ R + 2*p*K * eventCount _ (fun i => R i ∧ T i) := by
    rw [eventCount_pair hit, Finset.mul_sum]
    conv_rhs => simp only [eventCount, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases e : R i
    · simpa only [hit, e, true_and, ite_true, mul_one, C] using local_bound i
    simp [hit, e, eventCount]
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Transcript w))
  let D := eventCount _ (fun i => R i ∧ T i)
  have upper : 2 * ((p + 1) * (eventCount _ R * K)) ≤
      (2 * p + 1) * K * eventCount _ R + 2*p*K*D :=
    (Nat.mul_le_mul_left 2 h).trans ((show 2 * (2*p * eventCount _ hit) =
      4 * p * eventCount _ hit by ring).trans_le total)
  change eventCount _ R * K ≤ 2*p*D*K
  linarith only [upper]

variable (A : PolynomialSATBatchDecision) (P Q : Polynomial Nat) (M : Generator) {n : Nat}

def strength (Q : Polynomial Nat) (n : Nat) := Q.eval n + 1
def decoder := program A P (2 * (Q + 1)) M

def learns (n : Nat) (R : Index A n → Prop) :=
  ∃ s a, ∃ x : Index A n → Assignment A n, (∀ z, R z → valid A z (x z)) ∧
    advantage R (strength Q n) (fun z => orient s (prediction A P M a z)) x

theorem progress (R : Index A n → Prop) (ok : learns A P Q M n R) :
    ∃ b : (decoder A P Q M).Key n, eventCount _ R ≤
      2 * strength Q n * eventCount _ (fun z => R z ∧ (decoder A P Q M).covers b z) := by
  obtain ⟨s, a, x, sat, edge⟩ := ok
  have pos : 0 < strength Q n := Nat.succ_pos _
  have eq : (2 * (Q + 1)).eval n = 2 * strength Q n := by
    rw [eval_mul, eval_ofNat, eval_add, eval_one, strength]
  obtain ⟨v, hv⟩ := recover A P (2 * (Q + 1)) M (n := n) (by rw [eq]; positivity) s
  refine ⟨key A P _ M a v, (many pos edge).trans (Nat.mul_le_mul_left _ (eventCount_mono ?_))⟩
  rintro z ⟨hz, bias'⟩
  refine ⟨hz, hv a z ⟨x z, sat z hz, ?_⟩⟩
  rwa [eq]

def weak (n : Nat) :=
  let G := decoder A P Q M
  ∀ k, k ≤ 8 * strength Q n * positions A n → ∀ bank : G.Bank n k,
    Fintype.card (Sample A n) < 4 * eventCount _ (G.leftOver bank) →
    learns A P Q M n (G.leftOver bank)

theorem advice (acc : Accurate A) (cut : Nat) (h : ∀ n, cut ≤ n → weak A P Q M n) :
    H2Closure.DeterministicAdvice BitOracleCount.parityLanguage := by
  let G := decoder A P Q M
  have hn := (Writes.input (id : List Bool → List Bool)).length
  have hw := (hn.eval Q).add (Counts.constant _ 1)
  obtain ⟨B, cap⟩ := unary_bound (f := fun n => 8 * strength Q n * positions A n + 1)
    ((((Counts.constant _ 8).mul hw).mul (positions_writer A hn)).add (Counts.constant _ 1))
  apply H2Closure.advice_of_eventual_coverage G acc B cut
  intro m ge
  refine G.build_budget (8 * strength Q m) 4 ?_ _ (cap m)
  intro j small bank big
  obtain ⟨b, enough⟩ := progress A P Q M _ (h m ge j small bank big)
  exact ⟨b, big.le.trans ((Nat.mul_le_mul_left 4 enough).trans_eq (by ring))⟩

variable (B : PolynomialSATBatchDecision)

def target (a : Parallel.Seed A B n) (z : Index A n) : Assignment A n :=
  Parallel.post B (Parallel.word A z) (Parallel.order A z) a (Parallel.repliesAt A B a z)

theorem target_valid {a : Parallel.Seed A B n} (ha : Parallel.good A B a)
    (z : Index A n) (sat : ∃ y, valid A z y) : valid A z (target A B a z) := by
  have ok := Parallel.own_answers A B ha z sat
  rwa [Family.covers, Parallel.bundle_eval] at ok

/-- A hard residual is large in the original sample space. The same
residual defeats both orientations, every advice string and every
choice of valid targets, including the one computed by the SAT batch. -/
def hard (n : Nat) :=
  let G := decoder A P Q M
  ∃ k, k ≤ 8 * strength Q n * positions A n ∧ ∃ bank : G.Bank n k,
    let R := G.leftOver bank
    Fintype.card (Sample A n) < 4 * eventCount _ R ∧
    (∀ s a, ∀ x : Index A n → Assignment A n, (∀ z, R z → valid A z (x z)) →
      ¬ advantage R (strength Q n) (fun z => orient s (prediction A P M a z)) x) ∧
    ∃ b : Parallel.Seed A B n, Parallel.good A B b ∧
      ∀ z, R z → valid A z (target A B b z)

theorem hard_of_not_weak (ready : ∃ b : Parallel.Seed A B n, Parallel.good A B b)
    (no : ¬ weak A P Q M n) : hard A P Q M B n := by
  simp only [weak, not_forall] at no
  obtain ⟨k, le, bank, big, bad⟩ := no
  obtain ⟨b, good⟩ := ready
  exact ⟨k, le, bank, big, fun s a x sat adv => bad ⟨s, a, x, sat, adv⟩,
    b, good, fun z hz => target_valid A B good z hz.1⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard

namespace NPOracle.H2Closure

open Polynomial BitOracleTime RawSATBatch SATQueryCertificate TodaExistential.Timed BitOracleCount
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

/-- The predictor's advantage may be an average over both the residual
and the random mask. A single pair of advice and sign suffices at each step. -/
theorem h2_of_average_predictions (h : InBPPNPBatch parityLanguage)
    {A : PolynomialSATBatchDecision} (acc : Accurate A) (P Q : Polynomial Nat)
    (M : Generator) (cut : Nat)
    (ok : ∀ n, cut ≤ n → Hadamard.weak A P Q M n) : H2Collapse :=
  h2_collapse_npsv h (Hadamard.advice A P Q M acc cut ok).npsv

theorem parity_prediction_gap (h : InBPPNPBatch parityLanguage) (fail : ¬ H2Collapse) :
    ∃ A B : PolynomialSATBatchDecision, Accurate A ∧
      ∀ (P Q : Polynomial Nat) (M : Generator) (cut : Nat),
        ∃ n ≥ cut, Hadamard.hard A P Q M B n := by
  obtain ⟨A, B, acc, ready⟩ := Parallel.parity_pattern_rate h
  refine ⟨A, B, acc, fun P Q M cut => ?_⟩
  by_contra! no
  apply fail
  apply h2_of_average_predictions h acc P Q M cut
  intro n ge
  obtain ⟨b, hb, _⟩ := ready n
  exact Classical.byContradiction fun bad =>
    no n ge (Hadamard.hard_of_not_weak A P Q M B ⟨b, hb⟩ bad)

end NPOracle.H2Closure
