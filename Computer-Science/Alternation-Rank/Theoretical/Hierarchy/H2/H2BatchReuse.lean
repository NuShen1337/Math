import Theoretical.Hierarchy.H2.H2BatchAssignment

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Parallel

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks H2Closure
open FirstAssignment (cap code bounds code_timed)

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable (A B : PolynomialSATBatchDecision) {n : Nat}

abbrev W (A : PolynomialSATBatchDecision) (n : Nat) := width A (limit n)

private def bound (w : Nat) (q : List Bool) : BoundedWord w :=
  ⟨q.take w, by simp⟩

/-- Both strings are fixed before the occurrence is drawn. The second
string replaces the SAT replies. The clock only charges the deterministic
postprocessing and the formation of the query and the tape-dependent order. -/
def reuse : Family A where
  bits n := seedBits B (W A n) + answers B (W A n)
  length hn := by
    obtain ⟨s, a⟩ := clocks B (width_writer A (limit_writer hn))
    exact s.add a
  generate n key k q v :=
    let p := readPair (m := seedBits B (W A n)) key
    post B (bound (W A n) q) (Family.preference A k q v) p.1 p.2
  timed := by
    intro X s N hn x hx r hr i hi k hk a ha
    have hw := width_writer A (limit_writer hn)
    have hq := occurrence_writer A hn x hx r hr i hi k hk
    have hp := Family.preference_writer A hn k hk _ hq _ (Family.tape_writer A hn x hx r hr i hi k hk)
    obtain ⟨seed, answers'⟩ := Writes.blocks (n := fun z => answers B (W A (N z)))
      (clocks B hw).1 ha
    exact post_writer B hw (fun z => bound _ (occurrence A _ (x z)
      ((Decode.row A _ (r z)).1 (i z)) (k z))) (hq.take hw) _ hp _ seed _ answers'

def word (z : Index A n) : BoundedWord (W A n) :=
  ⟨occurrence A n (fun _ => true) z.1 z.2, size A n _ _ _⟩

def order (z : Index A n) : Assignment A n :=
  Family.preference A z.2 (word A z).val (view A (fun _ => true) z.1 z.2)

abbrev Seed (n : Nat) := Transcript (seedBits B (W A n))
abbrev Replies (n : Nat) := Transcript (answers B (W A n))

def bundle (a : Seed A B n) (v : Replies A B n) : (reuse A B).Key n :=
  pairEquiv _ _ (a, v)

def repliesAt (a : Seed A B n) (z : Index A n) : Replies A B n :=
  fun j => answerBit (ask B (word A z) (order A z) a j)

theorem bundle_eval (a : Seed A B n) (v : Replies A B n) (z : Index A n) :
    (reuse A B).propose (fun _ => true) z.1 z.2 (bundle A B a v) =
      post B (word A z) (order A z) a v := by
  have trim : bound (W A n) (word A z).val = word A z :=
    Subtype.ext (List.take_of_length_le (word A z).property)
  simp only [Family.propose, reuse, bundle, readPair_pairEquiv]
  exact congrArg (fun q => post B q (order A z) a v) trim

def good (a : Seed A B n) := validAll B (W A n) (decode B a)

theorem own_answers {a : Seed A B n} (ha : good A B a) (z : Index A n)
    (sat : Family.satisfiable A z) :
    (reuse A B).covers (bundle A B a (repliesAt A B a z)) z := by
  rw [Family.covers, bundle_eval]
  unfold repliesAt
  rw [post_ask]
  exact (ha (word A z) (order A z) sat).1

theorem good_seed (h : 3 * eventCount _ (fun a => ¬ validAll B (W A n) a) ≤
    Fintype.card (Seeds B (cap (W A n)))) : ∃ a : Seed A B n, good A B a := by
  have ex : ∃ y, validAll B (W A n) y := by
    by_contra! none
    have pos := Fintype.card_pos (α := Seeds B (cap (W A n)))
    have e : eventCount _ (fun a => ¬ validAll B (W A n) a) =
        Fintype.card (Seeds B (cap (W A n))) := by simp [eventCount, none]
    rw [e] at h
    omega
  obtain ⟨y, ok⟩ := ex
  have e : decode B (tableEquiv _ _ y) = y := funext fun i => readTable_tableEquiv y i
  exact ⟨tableEquiv _ _ y, by unfold good; rw [e]; exact ok⟩

def hits (a : Seed A B n) (R : Index A n → Prop) (v : Replies A B n) :=
  eventCount _ (fun z => R z ∧ (reuse A B).covers (bundle A B a v) z)

private def active (R : Index A n → Prop) :=
  Finset.univ.filter (fun z => @decide (R z) (Classical.propDecidable _))

private theorem active_mem {R : Index A n → Prop} {z : Index A n} :
    z ∈ active A R ↔ R z := by
  simp [active]

private theorem active_card (R : Index A n → Prop) :
    (active A R).card = eventCount _ R := by
  apply congrArg Finset.card
  ext z
  simp [active]

/-- Transport a table of SAT replies from one occurrence to another.
Acceptance uses the recipient's circuit and tape, so different correct
reply vectors can still give a hit. -/
def transfers (a : Seed A B n) (R : Index A n → Prop) :=
  ∑ z ∈ active A R, hits A B a R (repliesAt A B a z)

def patterns (a : Seed A B n) (R : Index A n → Prop) :=
  (active A R).image (repliesAt A B a)

/-- For a good seed, one fixed response vector covers at least the
reciprocal of the number of distinct answer vectors on the residual. -/
theorem best_pattern {a : Seed A B n} (ha : good A B a)
    (R : Index A n → Prop) (sat : ∀ z, R z → Family.satisfiable A z) :
    ∃ v, eventCount _ R ≤ (patterns A B a R).card * hits A B a R v := by
  classical
  obtain ⟨v, _, best⟩ := Finset.exists_max_image Finset.univ (hits A B a R) Finset.univ_nonempty
  refine ⟨v, ?_⟩
  let S := patterns A B a R
  let fiber := fun y => (active A R).filter fun z => (reuse A B).covers (bundle A B a y) z
  have sub : active A R ⊆ S.biUnion fiber := by
    intro z hz
    have ok := own_answers A B ha z (sat z ((active_mem A).mp hz))
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hz, Finset.mem_filter.mpr ⟨hz, ok⟩⟩
  have count (y) : (fiber y).card = hits A B a R y := by
    apply congrArg Finset.card
    ext z
    simp [fiber, active_mem]
  rw [← active_card]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ S, hits A B a R v := Finset.sum_le_sum fun y _ =>
      (count y).le.trans (best y (Finset.mem_univ _))
    _ = _ := by simp [S]

theorem best_transfer (a : Seed A B n) (R : Index A n → Prop) {p : Nat}
    (ok : eventCount _ R ^ 2 ≤ p * transfers A B a R) :
    ∃ v, eventCount _ R ≤ p * hits A B a R v := by
  obtain ⟨v, _, best⟩ := Finset.exists_max_image Finset.univ (hits A B a R) Finset.univ_nonempty
  refine ⟨v, ?_⟩
  by_cases empty : eventCount _ R = 0
  · simp [empty]
  have upper : transfers A B a R ≤ eventCount _ R * hits A B a R v := by
    calc
      _ ≤ ∑ _ ∈ active A R, hits A B a R v := Finset.sum_le_sum fun z _ =>
        best _ (Finset.mem_univ _)
      _ = _ := by simp [active_card]
  have h := ok.trans (Nat.mul_le_mul_left p upper)
  rw [pow_two, mul_left_comm p] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero empty)

theorem pattern_rate {a : Seed A B n} (ha : good A B a) :
    (reuse A B).rate n (patterns A B a (Family.satisfiable A)).card := by
  intro k _ bank _
  let R := (reuse A B).leftOver bank
  obtain ⟨y, ok⟩ := best_pattern A B ha R fun _ hz => hz.1
  refine ⟨bundle A B a y, ok.trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))⟩
  apply Finset.image_mono (repliesAt A B a)
  intro z hz
  have h : R z := (active_mem A).mp hz
  exact (active_mem A).mpr h.1

/-- It is enough for an independently drawn residual occurrence to
supply reusable answers with probability 1/p. -/
theorem transfer_rate {p : Nat}
    (ok : ∀ k, k ≤ p * scale A n * positions A n → ∀ bank : (reuse A B).Bank n k,
      let R := (reuse A B).leftOver bank
      Fintype.card (Sample A n) < scale A n * eventCount _ R →
        ∃ a, eventCount _ R ^ 2 ≤ p * transfers A B a R) :
    (reuse A B).rate n p := by
  intro k hk bank large
  obtain ⟨a, many⟩ := ok k hk bank large
  obtain ⟨v, hit⟩ := best_transfer A B a _ many
  exact ⟨bundle A B a v, hit⟩

/-- No promise on the answer distribution. The denominator counts
different response vectors on satisfiable occurrences only. -/
theorem parity_pattern_rate (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ A B : PolynomialSATBatchDecision, Accurate A ∧ ∀ n, ∃ a : Seed A B n,
      good A B a ∧ (reuse A B).rate n (patterns A B a (Family.satisfiable A)).card := by
  obtain ⟨C, acc, _⟩ := parity_advice h
  obtain ⟨D, ok⟩ := from_parity h
  refine ⟨C, D, acc, fun n => ?_⟩
  obtain ⟨a, ha⟩ := good_seed C D (ok (W C n))
  exact ⟨a, ha, pattern_rate C D ha⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Parallel
