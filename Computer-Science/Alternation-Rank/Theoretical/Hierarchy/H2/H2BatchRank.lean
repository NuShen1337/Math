import Theoretical.Hierarchy.H2.H2BatchReuse

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Parallel

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks H2Closure
open FirstAssignment (cap code bounds code_timed)

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable (A B : PolynomialSATBatchDecision) {n : Nat}


private theorem count_eq {d : Nat} (b : Transcript d) :
    countBits b = (Finset.univ.filter fun j => b j = true).card := by
  rw [countBits, List.sum_ofFn, Finset.card_filter]

private theorem count_le {d : Nat} (b : Transcript d) : countBits b ≤ d := by
  rw [count_eq]
  simpa only [Fintype.card_fin] using Finset.card_le_univ
    (Finset.univ.filter fun j => b j = true)

private theorem exact_mask {d : Nat} (b v : Transcript d)
    (le : countBits b ≤ countBits v) (sub : ∀ j, v j = true → b j = true) : v = b := by
  rw [count_eq, count_eq] at le
  have h := Finset.eq_of_subset_of_card_le (fun j hv => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, sub j (Finset.mem_filter.mp hv).2⟩) le
  funext j
  apply Bool.eq_iff_iff.mpr
  simpa using (show j ∈ (Finset.univ.filter fun i => v i = true) ↔
    j ∈ (Finset.univ.filter fun i => b i = true) from h ▸ Iff.rfl)

variable {w : Nat}

def proofWidth (w : Nat) := width B (cap w)
abbrev Proof (w : Nat) := Transcript (answers B w * proofWidth B w)

theorem ask_bound (q : BoundedWord w) (r : Transcript w) (a : Transcript (seedBits B w))
    (i : Fin (answers B w)) : (ask B q r a i).length ≤ proofWidth B w := by
  let jp := (finProdFinEquiv.symm i : Fin w × Fin (reps B w * slots B (cap w)))
  let sk := (finProdFinEquiv.symm jp.2 : Fin (reps B w) × Fin (slots B (cap w)))
  exact query_bound B (cap w) (code q r jp.1) (bounds q r jp.1).2 (decode B a sk.1) sk.2

/-- A rank is a lower bound on the number of YES answers. The only
extra inputs are a candidate mask and the assignments it claims. -/
def certify (q : BoundedWord w) (r : Transcript w) (a : Transcript (seedBits B w))
    (t : Nat) (v : Transcript (answers B w)) (y : Proof B w) : Bool :=
  decide (t ≤ countBits v) && (List.ofFn fun i =>
    !v i || (paddedCircuit (proofWidth B w) (ask B q r a i)).eval (readTable y i)).all id

theorem certify_iff (q : BoundedWord w) (r : Transcript w) (a : Transcript (seedBits B w))
    (t : Nat) (v : Transcript (answers B w)) (y : Proof B w) :
    certify B q r a t v y = true ↔ t ≤ countBits v ∧ ∀ i, v i = true →
      (paddedCircuit (proofWidth B w) (ask B q r a i)).eval (readTable y i) = true := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, id_eq, Bool.or_eq_true,
    Bool.not_eq_true']
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  cases v i <;> simp

theorem supply (a : Seed A B n) (z : Index A n) :
    let v := repliesAt A B a z
    ∃ y, certify B (word A z) (order A z) a (countBits v) v y = true := by
  let v := repliesAt A B a z
  let q := fun i => ask B (word A z) (order A z) a i
  let d := proofWidth B (W A n)
  have ex (i) : ∃ u, v i = true → (paddedCircuit d (q i)).eval u = true := by
    by_cases h : v i = true
    · have yes : answerBit (q i) = true := h
      rw [← padded_circuit_sat_bit d _ (ask_bound B _ _ _ _), circuit_sat_bit_true] at yes
      obtain ⟨u, hu⟩ := yes
      exact ⟨u, fun _ => hu⟩
    exact ⟨fun _ => false, fun e => (h e).elim⟩
  choose u hu using ex
  refine ⟨tableEquiv _ _ u, (certify_iff _ _ _ _ _ _ _).mpr ⟨le_rfl, fun i hi => ?_⟩⟩
  rw [readTable_tableEquiv]
  exact hu i hi

theorem unique_mask (a : Seed A B n) (z : Index A n) (v : Replies A B n)
    (y : Proof B (W A n))
    (pass : certify B (word A z) (order A z) a (countBits (repliesAt A B a z)) v y = true) :
    v = repliesAt A B a z := by
  obtain ⟨le, check⟩ := (certify_iff _ _ _ _ _ _ _).mp pass
  refine exact_mask _ _ le fun i hi => ?_
  rw [repliesAt, ← padded_circuit_sat_bit _ _ (ask_bound B _ _ _ i), circuit_sat_bit_true]
  exact ⟨_, check i hi⟩

section Clock

variable {Z : Type} {s : Z → List Bool} {D t : Z → Nat}

theorem certificate_sizes (hd : Counts s D) :
    Counts s (fun z => answers B (D z)) ∧
      Counts s (fun z => answers B (D z) * proofWidth B (D z)) := by
  have hc : Counts s (fun z => cap (D z)) :=
    ((Counts.constant _ 5).mul hd).add (Counts.constant _ 2)
  have h := (clocks B hd).2
  exact ⟨h, h.mul (width_writer B hc)⟩

theorem certify_writer (hd : Counts s D)
    (q : ∀ z, BoundedWord (D z)) (hq : Writes s (fun z => (q z).val))
    (r : ∀ z, Transcript (D z)) (hr : Writes s (fun z => List.ofFn (r z)))
    (a : ∀ z, Transcript (seedBits B (D z))) (ha : Writes s (fun z => List.ofFn (a z)))
    (ht : Counts s t)
    (v : ∀ z, Transcript (answers B (D z))) (hv : Writes s (fun z => List.ofFn (v z)))
    (y : ∀ z, Proof B (D z)) (hy : Writes s (fun z => List.ofFn (y z))) :
    Tests s (fun z => certify B (q z) (r z) (a z) (t z) (v z) (y z)) := by
  let K := fun z => answers B (D z)
  have hk := (clocks B hd).2
  have hc : Counts s (fun z => cap (D z)) :=
    ((Counts.constant _ 5).mul hd).add (Counts.constant _ 2)
  have col := Counts.column s K
  have bit := Tests.digit (hv.row K) (fun z => z.2) col
  have enough := ht.le (Counts.bits hk v bit)
  have req := ask_writer B (hd.row K) (fun z => q z.1) (hq.row K) (fun z => r z.1)
    (hr.row K) (fun z => a z.1) (ha.row K) (fun z => z.2) col
  have row := Writes.subrow ((width_writer B hc).row K)
    (bits := fun z => y z.1) (hy.row K) (fun z => z.2) col
  have ev := SATPorts.padded_writer req _ row (fun z => ask_bound B _ _ _ z.2)
  exact enough.and (Tests.allBits hk _ (bit.not.or ev))

end Clock

/-- The accepting branch must exist, and *every* accepting branch
must give a satisfying assignment. The mask and proof are existential
inputs to this test, not extra data delivered by the query. -/
def forces (a : Seed A B n) (t : Nat) (z : Index A n) : Prop :=
  let pass := certify B (word A z) (order A z) a t
  (∃ v y, pass v y = true) ∧ ∀ v y, pass v y = true →
    (reuse A B).covers (bundle A B a v) z

def rank (a : Seed A B n) (z : Index A n) : Fin (answers B (W A n) + 1) :=
  ⟨countBits (repliesAt A B a z), Nat.lt_succ_of_le (count_le _)⟩

theorem rank_forces {a : Seed A B n} (ha : good A B a) (z : Index A n)
    (sat : Family.satisfiable A z) : forces A B a (rank A B a z).val z := by
  refine ⟨⟨_, supply A B a z⟩, fun v y h => ?_⟩
  rw [unique_mask A B a z v y h]
  exact own_answers A B ha z sat

theorem rank_coverage {a : Seed A B n} (ha : good A B a)
    (R : Index A n → Prop) (sat : ∀ z, R z → Family.satisfiable A z) :
    ∃ t : Fin (answers B (W A n) + 1), eventCount _ R ≤
      (answers B (W A n) + 1) * eventCount _ (fun z => R z ∧ forces A B a t.val z) := by
  let E := fun (t : Fin (answers B (W A n) + 1)) z => R z ∧ forces A B a t.val z
  obtain ⟨t, _, best⟩ := Finset.exists_max_image Finset.univ (fun t => eventCount _ (E t))
    Finset.univ_nonempty
  refine ⟨t, le_trans (eventCount_mono (Q := fun z => ∃ i, E i z) fun z hz =>
    ⟨rank A B a z, hz, rank_forces A B ha z (sat z hz)⟩) ?_⟩
  exact (eventCount_union_fin E).trans
    ((Finset.sum_le_sum fun i hi => best i hi).trans_eq (by simp [E]))

/-- There are polynomially many counts. One count forces correct
outputs on an inverse-polynomial fraction of *every given* residual
set. The count may depend on that set. Generating a passing certificate
for a sampled occurrence is a separate search problem. -/
theorem parity_rank_coverage (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (A B : PolynomialSATBatchDecision) (P : Polynomial Nat), Accurate A ∧
      ∀ n, ∃ a : Seed A B n, good A B a ∧
        ∀ R : Index A n → Prop, (∀ z, R z → Family.satisfiable A z) →
          ∃ t : Fin (answers B (W A n) + 1), eventCount _ R ≤
            P.eval n * eventCount _ (fun z => R z ∧ forces A B a t.val z) := by
  obtain ⟨C, D, acc, ready⟩ := parity_pattern_rate h
  have hn := (Writes.input (id : List Bool → List Bool)).length
  have hk := (clocks D (width_writer C (limit_writer hn))).2
  obtain ⟨P, bound⟩ := unary_bound (f := fun n => answers D (W C n) + 1)
    (hk.add (Counts.constant _ 1))
  refine ⟨C, D, P, acc, fun n => ?_⟩
  obtain ⟨a, ha, _⟩ := ready n
  refine ⟨a, ha, fun R sat => ?_⟩
  obtain ⟨t, ok⟩ := rank_coverage C D ha R sat
  exact ⟨t, ok.trans (Nat.mul_le_mul_right _ (bound n))⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Parallel
