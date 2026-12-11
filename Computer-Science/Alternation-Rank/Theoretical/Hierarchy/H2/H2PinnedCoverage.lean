import Theoretical.Hierarchy.H2.H2PinnedBatch

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Pinned

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks H2Lowness ThresholdEncoding

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {n : Nat} (B : PolynomialSATBatchDecision)

def column (n : Nat) : Fin (arity n) :=
  ⟨0, by unfold arity; rw [selectedParityFieldWidth]; exact BinarySumCheckField.width_pos _ _⟩

def rep (n : Nat) : Fin (copies n) :=
  ⟨0, by
    have hh : 0 < arity n := (column n).pos
    unfold copies parityRepeats amplificationCopies parityErrorDenominator
    positivity⟩

def slot (j : Fin (degree n + 1)) (i : Fin (arity n)) (s : Fin (copies n)) :
    Fin (positions B n) :=
  finProdFinEquiv (j, finProdFinEquiv (i, finProdFinEquiv (s,
    (⟨0, by unfold slots; omega⟩ : Fin (slots B (limit n))))))

def firstSlot (n : Nat) : Fin (positions B n) := slot B (n := n) 0 (column n) (rep n)

theorem slot_zero : (firstSlot B n).val = 0 := by
  simp [firstSlot, slot, finProdFinEquiv, column, rep]

theorem sizes (x : Transcript n) (d : Dir n) (j : Fin (degree n + 1)) (i : Fin (arity n)) :
    n ≤ (coordinate n x d j i).length ∧ (coordinate n x d j i).length ≤ limit n := by
  constructor
  · simp only [coordinate, parityPointQuery, rawResidueQuery, encodeParityCircuit,
      List.length_append, unary_length, parityTailWidth]
    omega
  obtain ⟨m, hm, irr, _⟩ := selected_parity_field n
  have h := Option.some.inj (hm.symm.trans (UniformLine.found n))
  subst m
  let : Fact (Irreducible (monicCandidate _ (UniformLine.modulus n))) := ⟨irr⟩
  let : DecidableEq (Residue (UniformLine.modulus n)) := Classical.decEq _
  obtain ⟨e, c, he, hc⟩ := quotient_coordinates_exist (UniformLine.modulus n)
  exact parity_coordinate_word_bound n _ (column n).pos e he c hc _ _

private theorem read_head {m : Nat} (starts : Starts B) (w : List Bool)
    (le : w.length ≤ m) (r : Transcript (B.coins.eval m)) :
    ∃ h : w.length ≤ B.coins.eval m,
      query B m w r ⟨0, by unfold slots; omega⟩ = pin (padCoinPrefix h r) := by
  obtain ⟨fit, start⟩ := starts
  have mono := nat_polynomial_eval_monotone B.coins le
  refine ⟨(fit _).trans mono, ?_⟩
  simp only [query, PaddedBatch.tape, dite_eq_left mono, start, Option.getD_some]
  rfl

theorem read_slot (starts : Starts B) (x : Transcript n) (d : Dir n) (r : Random B n)
    (j : Fin (degree n + 1)) (i : Fin (arity n)) (s : Fin (copies n)) :
    ∃ h : (coordinate n x d j i).length ≤ seeds B n,
      occurrence B n x (d,r) (slot B j i s) = pin (padCoinPrefix h (r s)) := by
  simp only [occurrence, slot, Equiv.symm_apply_apply]
  exact read_head B starts _ (sizes x d j i).2 _

def repetition (k : Fin (positions B n)) : Fin (copies n) :=
  let ji := (finProdFinEquiv.symm k :
    Fin (degree n + 1) × Fin (arity n * block B n))
  let ir := (finProdFinEquiv.symm ji.2 : Fin (arity n) × Fin (block B n))
  (finProdFinEquiv.symm ir.2 : Fin (copies n) × Fin (slots B (limit n))).1

def copy (k : Fin (positions B n)) (v : Sample B n) : Assignment B n :=
  fun j => (List.ofFn (v.2 (repetition B k)))[j.val]?.getD false

theorem copy_writer {Z : Type} {s : Z → List Bool} {N : Z → Nat} (hn : Counts s N)
    (x : ∀ z, Transcript (N z))
    (r : ∀ z, Transcript (rowBits B (N z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (i : ∀ z, Fin (trials B (N z))) (hi : Counts s (fun z => (i z).val))
    (k : ∀ z, Fin (positions B (N z))) (hk : Counts s (fun z => (k z).val)) :
    Writes s (fun z => List.ofFn (copy B (k z)
      (view B (x z) ((Decode.row B (N z) (r z)).1 (i z)) (k z)))) := by
  have ns := slots_writer B (limit_writer hn)
  have br := (repeats_writer hn).mul ns
  have b := (UniformLine.parameters hn).1.mul br
  have t := random_writer B hn r hr i hi (fun z => repetition B (k z))
    (((hk.mod b).mod br).div ns)
  let w := fun z => width B (limit (N z))
  apply Writes.digits (width_writer B (limit_writer hn))
  exact (t.row w).bit (Counts.column s w)

private theorem copy_prefix {m l w : Nat} (a : m ≤ l) (b : m ≤ w) (t : Transcript l) :
    padCoinPrefix b (fun j => (List.ofFn t)[j.val]?.getD false) = padCoinPrefix a t := by
  funext j
  simp [padCoinPrefix, j.isLt.trans_le a]
  rfl

theorem copied (starts : Starts B) (x : Transcript n) (u : Sample B n)
    (j : Fin (degree n + 1)) (i : Fin (arity n)) (s : Fin (copies n)) :
    (paddedCircuit (width B (limit n)) (occurrence B n x u (slot B j i s))).eval
      (copy B (slot B j i s) (view B x u (slot B j i s))) = true := by
  obtain ⟨d, r⟩ := u
  obtain ⟨h, eq⟩ := read_slot B starts x d r j i s
  have le := size B n x (d,r) (slot B j i s)
  rw [eq] at le ⊢
  apply (pin_eval _ _ ((pin_le _).trans le)).mpr
  have pos : repetition B (slot B j i s) = s := by
    simp only [repetition, slot, Equiv.symm_apply_apply]
  unfold copy
  rw [pos]
  exact copy_prefix h _ (r s)

variable {B} (G : Family B)

/-- Try the coins of the actual simulator call. A failed local test
leaves the original search procedure in charge of that query. -/
def withCoins : Family B where
  bits := G.bits
  length := G.length
  generate n a k q v :=
    if (paddedCircuit (width B (limit n)) q).eval (copy B k v) then copy B k v
    else G.generate n a k q v
  timed := by
    intro Z s N hn x hx r hr i hi k hk a ha
    have hq := occurrence_writer B hn x hx r hr i hi k hk
    have hc := copy_writer B hn x r hr i hi k hk
    have yes := SATPorts.padded_writer hq _ hc (fun _ => size B _ _ _ _)
    have hg := G.timed hn x hx r hr i hi k hk a ha
    refine (Writes.branch yes hc hg).eq fun z => ?_
    simp only [apply_ite List.ofFn]

theorem covers_coins (a : G.Key n) (z : Index B n) :
    (withCoins G).covers a z ↔
      valid B z (copy B z.2 (view B (fun _ => true) z.1 z.2)) ∨ G.covers a z := by
  simp only [Family.covers, Family.propose, withCoins, valid]
  split <;> simp_all

theorem covers_slot (starts : Starts B) (a : G.Key n) (u : Sample B n)
    (j : Fin (degree n + 1)) (i : Fin (arity n)) (s : Fin (copies n)) :
    (withCoins G).covers a (u, slot B j i s) :=
  (covers_coins G a _).mpr (.inl (copied B starts _ _ _ _ _))

open Family

/-- Only queries missed by the proposed copy need a density bound.
In particular, a long pinned conjunction costs no random guesses. -/
theorem coins_rate (B : PolynomialSATBatchDecision) (p : Nat) (hp : 0 < p)
    (residual : ∀ z : Index B n, (∃ y, valid B z y) →
      ¬valid B z (copy B z.2 (view B (fun _ => true) z.1 z.2)) →
      2 ^ width B (limit n) ≤ p * eventCount _ (valid B z)) :
    (withCoins (sampled B)).rate n p := by
  classical
  let hits' := fun (a : Assignment B n) (z : Index B n) => (withCoins (sampled B)).covers a z
  have per (z : Index B n) (sat : ∃ y, valid B z y) :
      2 ^ width B (limit n) ≤ p * eventCount _ (fun a => hits' a z) := by
    by_cases h : valid B z (copy B z.2 (view B (fun _ => true) z.1 z.2))
    · have all (a : Assignment B n) : hits' a z := (covers_coins _ _ _).mpr (Or.inl h)
      simpa [eventCount, all, Assignment, Transcript] using
        (Nat.le_mul_of_pos_left (2 ^ width B (limit n)) hp)
    · have he : (fun a => hits' a z) = (fun a : Assignment B n => (sampled B).covers a z) := by
        funext a
        exact propext ((covers_coins (sampled B) a z).trans (or_iff_right h))
      rw [he, sampled_count B z]
      exact residual z sat h
  intro b _ bank _
  let R := (withCoins (sampled B)).leftOver bank
  let E : Assignment B n × Index B n → Prop := fun t => R t.2 ∧ hits' t.1 t.2
  let cnt (a : Assignment B n) := eventCount _ (fun z => E (a,z))
  obtain ⟨a, _, best⟩ := Finset.exists_max_image Finset.univ cnt Finset.univ_nonempty
  have av : eventCount _ E ≤ 2 ^ width B (limit n) * cnt a := by
    rw [eventCount_pair]
    exact (Finset.sum_le_sum fun t ht => best t ht).trans_eq (by simp [Assignment, Transcript])
  refine ⟨a, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ width B (limit n) by positivity)
  rw [mul_left_comm]
  refine le_trans ?_ (Nat.mul_le_mul_left p av)
  change 2 ^ _ * eventCount _ R ≤ _
  conv_rhs => rw [← eventCount_equiv (Equiv.prodComm _ _) E, eventCount_pair, Finset.mul_sum]
  rw [eventCount, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  change 2 ^ _ * (if R z then 1 else 0) ≤ p * eventCount (Assignment B n) (fun a => R z ∧ hits' a z)
  by_cases h : R z
  · simp only [h, ite_true, true_and, mul_one]
    exact per z h.1
  · simp [h]

theorem coins_wire_rate (B : PolynomialSATBatchDecision) (n : Nat) :
    (withCoins (sampled B)).rate n (2 ^ inputLimit (width B (limit n))) := by
  refine coins_rate B _ (by positivity) fun z sat _ => ?_
  have le := size B n (fun _ => true) z.1 z.2
  refine (padded_density _ le sat).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
  unfold inputLimit
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sqrt_le_sqrt (by omega)) _)

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Pinned
