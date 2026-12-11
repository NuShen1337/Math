import Theoretical.Hierarchy.H2.H2DynamicAssignment

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {b : Nat}

namespace Family

variable {A : PolynomialSATBatchDecision} {n : Nat} (G : Family A)

def covers (a : G.Key n) (z : Index A n) :=
  valid A z (G.propose (fun _ => true) z.1 z.2 a)

def leftOver (bank : G.Bank n b) (z : Index A n) :=
  (∃ y, valid A z y) ∧ ¬ ∃ i : Fin b, G.covers (readTable bank i) z

def wrong (x : Transcript n) (bank : G.Bank n b) (k : Fin (positions A n))
    (u : Sample A n) :=
  G.mask x u bank k ≠ honest A x u k

theorem wrong_iff (bank : G.Bank n b) (z : Index A n) :
    G.wrong (fun _ => true) bank z.2 z.1 ↔ G.leftOver bank z := by
  rw [wrong, ne_eq, Bool.eq_iff_iff]
  simp only [mask, honest, hit, decide_eq_true_eq, circuit_sat_bit_true, read_candidates,
    leftOver, covers, valid]
  have lemma' {P Q : Prop} (h : P → Q) : (¬(P ↔ Q)) ↔ Q ∧ ¬ P := by tauto
  exact lemma' fun ⟨_, ok⟩ => ⟨_, ok⟩

private def atPoint (k : Fin (positions A n)) (v : Sample A n) :=
  let ji : Fin (degree n+1) × Fin (arity n * block A n) := finProdFinEquiv.symm k
  let ir : Fin (arity n) × Fin (block A n) := finProdFinEquiv.symm ji.2
  let rs : Fin (copies n) × Fin (slots A (limit n)) := finProdFinEquiv.symm ir.2
  query A (limit n) (parityPointQuery n (UniformLine.modulus n) v.1 ir.1) (v.2 rs.1) rs.2

private theorem read_point (x : Transcript n) (u : Sample A n) (k : Fin (positions A n)) :
    occurrence A n x u k = atPoint k (view A x u k) := by
  unfold occurrence atPoint coordinate view
  rfl

theorem same_query (x y : Transcript n) (u v : Sample A n) (k : Fin (positions A n))
    (e : view A x u k = view A y v k) :
    occurrence A n x u k = occurrence A n y v k :=
  (read_point x u k).trans ((congrArg (atPoint k) e).trans (read_point y v k).symm)

/-- The joint distribution of the query and its local view at a fixed
slot is independent of the input word. -/
theorem slot_law (x y : Transcript n) (k : Fin (positions A n))
    (P : List Bool → Sample A n → Prop) :
    eventCount _ (fun u => P (occurrence A n x u k) (view A x u k)) =
      eventCount _ (fun u => P (occurrence A n y u k) (view A y u k)) := by
  obtain ⟨f, hf⟩ := view_equiv A x k
  obtain ⟨g, hg⟩ := view_equiv A y k
  let e := f.trans g.symm
  conv_rhs => rw [← eventCount_equiv e]
  congr 1
  funext u
  have same : view A x u k = view A y (e u) k := by
    rw [← hf, ← hg]
    exact (g.apply_symm_apply (f u)).symm
  exact congrArg₂ P (same_query x y u (e u) k same) same

theorem same_slot (x y : Transcript n) (u v : Sample A n)
    (bank : G.Bank n b) (k : Fin (positions A n))
    (e : view A x u k = view A y v k) :
    G.wrong x bank k u ↔ G.wrong y bank k v := by
  have eq := same_query x y u v k e
  let P := fun (q : List Bool) (t : Sample A n) =>
    hit (tableEquiv b _ (fun i => G.generate n (readTable bank i) k q t)) q ≠
      circuitSATBit (paddedCircuit (width A (limit n)) q)
  exact Iff.of_eq (congrArg₂ P eq e)

theorem wrong_transfer (x y : Transcript n) (bank : G.Bank n b) (k : Fin (positions A n)) :
    eventCount _ (G.wrong x bank k) = eventCount _ (G.wrong y bank k) := by
  exact slot_law x y k (fun q t =>
    hit (tableEquiv b _ (fun i => G.generate n (readTable bank i) k q t)) q ≠
      circuitSATBit (paddedCircuit (width A (limit n)) q))

/-- Slot errors may be correlated. The expected number of missed
satisfiable slots transfers exactly, and bounds the mask failure rate. -/
theorem wrong_total (x : Transcript n) (bank : G.Bank n b) :
    (∑ k, eventCount _ (G.wrong x bank k)) = eventCount _ (G.leftOver bank) := by
  rw [← eventCount_equiv (Equiv.prodComm _ _) (G.leftOver bank), eventCount_pair]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [G.wrong_transfer x (fun _ => true)]
  congr 1
  funext u
  exact propext (G.wrong_iff bank (u, k))

def missed (x : Transcript n) (bank : G.Bank n b) (u : Sample A n) :=
  G.mask x u bank ≠ honest A x u

theorem missed_le (x : Transcript n) (bank : G.Bank n b) :
    eventCount _ (G.missed x bank) ≤ eventCount _ (G.leftOver bank) := by
  rw [← G.wrong_total x bank]
  refine le_trans (eventCount_mono ?_) (eventCount_union_fin (G.wrong x bank))
  intro u h
  by_contra! no
  exact h (funext fun k => Classical.byContradiction (no k))

theorem prediction_bound (acc : Accurate A) (x : Transcript n)
    (answers : Sample A n → Transcript (positions A n)) :
    100 * eventCount _ (fun u => prediction A n x u (answers u) ≠ wordCircuitParity (List.ofFn x)) ≤
      Fintype.card (Sample A n) + 100 * eventCount _ (fun u => answers u ≠ honest A x u) := by
  classical
  let bad (u : Sample A n) := prediction A n x u (honest A x u) ≠ wordCircuitParity (List.ofFn x)
  let lost := fun u => answers u ≠ honest A x u
  have sub : eventCount _ (fun u => prediction A n x u (answers u) ≠ wordCircuitParity (List.ofFn x)) ≤
      eventCount _ bad + eventCount _ lost := by
    refine le_trans (b := eventCount _ (fun u => bad u ∨ lost u)) (eventCount_mono ?_) ?_
    · intro u fail
      refine or_iff_not_imp_right.mpr fun h => ?_
      have eq : answers u = honest A x u := Classical.byContradiction h
      rw [eq] at fail
      exact fail
    · change _ ≤ _ + eventCount _ lost
      simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => by
        by_cases h : bad u <;> by_cases h' : lost u <;> simp [h, h']
  have real := honest_error A acc x
  change 100 * eventCount _ bad ≤ _ at real
  refine (Nat.mul_le_mul_left 100 sub).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_right real _

theorem vote_error (acc : Accurate A) (x : Transcript n) (bank : G.Bank n b) :
    100 * eventCount _ (fun u => G.vote x u bank ≠ wordCircuitParity (List.ofFn x)) ≤
      Fintype.card (Sample A n) + 100 * eventCount _ (G.leftOver bank) := by
  exact (prediction_bound acc x (fun u => G.mask x u bank)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (G.missed_le x bank)) _)

def fails (bank : G.Bank n b) (x : Transcript n) (tapes : Fin (trials A n) → Sample A n) :=
  trials A n ≤ 2 * repetitionErrors (fun u => G.vote x u bank ≠ wordCircuitParity (List.ofFn x)) tapes

theorem good_response (x : Transcript n) (bank : G.Bank n b) (row : Row A n)
    (ok : ¬ G.fails bank x row.1) :
    G.majority x row bank = wordCircuitParity (List.ofFn x) ∧
      (check A n x row (wordCircuitParity (List.ofFn x)) (G.response x row bank) = true ↔
        row.2.val ≤ countBits (fun j : Fin (trials A n * positions A n) =>
          (G.response x row bank).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) := by
  let v := fun i => G.vote x (row.1 i) bank
  let g := wordCircuitParity (List.ofFn x)
  have eq : repetitionErrors (fun a => a ≠ g) v =
      repetitionErrors (fun u => G.vote x u bank ≠ g) row.1 := by
    unfold repetitionErrors
    rfl
  have h := count_win v g (fun le => ok (by rw [eq] at le; exact le))
  exact ⟨h.1, (G.response_check x row bank g).trans (and_iff_left h.2)⟩

/-- Conditional on the measured reference loss, one draw of all the
tapes suffices simultaneously for every input with probability ≥ 2/3. -/
theorem simultaneous (acc : Accurate A) (bank : G.Bank n b)
    (small : 4 * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n)) :
    3 * eventCount _ (fun tapes => ∃ x, G.fails bank x tapes) ≤
      Fintype.card (Fin (trials A n) → Sample A n) := by
  let T := Fin (trials A n) → Sample A n
  have h (x : Transcript n) : 3 * 2 ^ n * eventCount T (G.fails bank x) ≤ Fintype.card T := by
    have rate := G.vote_error acc x bank
    have arith (a b c : Nat) (e : 100 * a ≤ b + 100 * c) (s : 4 * c ≤ b) :
        3 * a ≤ b := by omega
    exact tail A (fun u => G.vote x u bank ≠ wordCircuitParity (List.ofFn x)) (arith _ _ _ rate small) n
  have card : Fintype.card (Transcript n) = 2 ^ n := by simp [Transcript]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ n by positivity)
  rw [← mul_assoc, mul_comm _ 3]
  refine (Nat.mul_le_mul_left _ (eventCount_union_fin (G.fails bank))).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun x _ => h x)).trans_eq (by simp [card, T])

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search
