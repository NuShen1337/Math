import Theoretical.Hierarchy.H2.H2FirstAssignment

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound slots width adviceTapeCount

noncomputable section

namespace Family

open BinaryResidue.Uniform BinarySumCheckField

variable {Z : Type} {s : Z → List Bool} {m N : Z → Nat}

variable (A : PolynomialSATBatchDecision) {n : Nat}

theorem flat_timed (hm : Counts s m) (hn : Counts s N)
    (f : ∀ z, Fin (m z) → Transcript (N z))
    (hf : Writes (rowInput s m) (fun z => List.ofFn (f z.1 z.2))) :
    Writes s (fun z => List.ofFn (tableEquiv _ _ (f z))) := by
  let k := fun z => m z * N z
  apply Writes.digits (hm.mul hn)
  have slot := Counts.column s k
  have u := hf.pull (fun z : Rows k => ⟨z.1, (finProdFinEquiv.symm z.2).1⟩)
    ((slot.div (hn.row k)).unary.append ((Writes.input s).row k))
  exact Tests.digit (f := fun z : Rows k => f z.1 (finProdFinEquiv.symm z.2).1) u
    (fun z => (finProdFinEquiv.symm z.2).2) (slot.mod (hn.row k))

def tape (u : Sample A n) : List Bool :=
  List.ofFn (tableEquiv n (arity n) (fun i => vectorCode _ (u.1 i))) ++
    List.ofFn (tableEquiv (copies n) (seeds A n) u.2)

private theorem view_parts (x : Transcript n) (u : Sample A n) (k : Fin (positions A n)) :
    tape A (view A x u k) =
      let ji := (finProdFinEquiv.symm k :
        Fin (degree n + 1) × Fin (arity n * block A n))
      List.ofFn (tableEquiv n (arity n) (fun j =>
        vectorCode _ (affinePointCode (UniformLine.modulus n) x (selectedParityNodes n ji.1) u.1 j))) ++
        List.ofFn (tableEquiv (copies n) (seeds A n) u.2) := by
  unfold view tape
  rfl

theorem tape_writer (hn : Counts s N)
    (x : ∀ z, Transcript (N z)) (hx : Writes s (fun z => List.ofFn (x z)))
    (r : ∀ z, Transcript (rowBits A (N z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (i : ∀ z, Fin (trials A (N z))) (hi : Counts s (fun z => (i z).val))
    (k : ∀ z, Fin (positions A (N z))) (hk : Counts s (fun z => (k z).val)) :
    Writes s (fun z => tape A (view A (x z) ((Decode.row A (N z) (r z)).1 (i z)) (k z))) := by
  let ji := fun z => (finProdFinEquiv.symm (k z) :
    Fin (degree (N z) + 1) × Fin (arity (N z) * block A (N z)))
  obtain ⟨hh, size, coins, _, hp⟩ := UniformLine.parameters hn
  have cnt := repeats_writer hn
  have ns := slots_writer A (limit_writer hn)
  have loc := hk.div (hh.mul (cnt.mul ns))
  have nodes := selected_nodes hn (parity_constraints_writer hn).degree
  have node := nodes.pull (fun z => ⟨z, (ji z).1⟩) (loc.unary.append (Writes.input s))
  have data := sample_writer A hn r hr i hi
  have split := Writes.blocks (n := fun z => copies (N z) * seeds A (N z)) coins data
  have dir := UniformLine.read_direction hn _ split.1
  let u := fun z => (Decode.row A (N z) (r z)).1 (i z)
  have pos (z) : 0 < selectedParityFieldWidth (N z) := by
    rw [selectedParityFieldWidth]
    exact width_pos _ _
  have point := affine_point (v := fun z => selectedParityNodes (N z) (ji z).1) hh size pos hp x hx node (fun z => (u z).1) dir
  have a := flat_timed hn hh (fun z j => vectorCode _ (affinePointCode (UniformLine.modulus (N z))
    (x z) (selectedParityNodes (N z) (ji z).1) (u z).1 j)) point
  let c := fun z => copies (N z)
  have rnd := random_writer A (hn.row c) (fun z => r z.1) (hr.row c)
    (fun z => i z.1) (hi.row c) (fun z => z.2) (Counts.column s c)
  exact (a.append (flat_timed cnt ((limit_writer hn).eval A.coins) (fun z => (u z).2) rnd)).eq
    fun z => (view_parts A (x z) (u z) (k z)).symm

/-- The query and a cyclic window of the sampled bits specify a preferred
assignment. A bit past the query or on an empty tape defaults to false. -/
def preference (k : Fin (positions A n)) (q : List Bool) (u : Sample A n) : Assignment A n :=
  fun j => Bool.xor (q[j.val]?.getD false) ((tape A u)[(j.val + k.val) % (tape A u).length]?.getD false)

theorem preference_writer (hn : Counts s N)
    (k : ∀ z, Fin (positions A (N z))) (hk : Counts s (fun z => (k z).val))
    (q : Z → List Bool) (hq : Writes s q) (u : ∀ z, Sample A (N z))
    (hu : Writes s (fun z => tape A (u z))) :
    Writes s (fun z => List.ofFn (preference A (k z) (q z) (u z))) := by
  let w := fun z => width A (limit (N z))
  apply Writes.digits (width_writer A (limit_writer hn))
  have j := Counts.column s w
  exact ((hq.row w).bit j).xor ((hu.row w).bit ((j.add (hk.row w)).mod (hu.length.row w)))

def sampled : Family A where
  bits n := width A (limit n)
  length hn := width_writer A (limit_writer hn)
  generate _ a k q u := H2Closure.FirstAssignment.offset a (preference A k q u)
  timed hn x hx r hr i hi k hk a ha :=
    H2Closure.FirstAssignment.offset_timed (width_writer A (limit_writer hn)) a _ ha
      (preference_writer A hn k hk _ (occurrence_writer A hn x hx r hr i hi k hk) _
        (tape_writer A hn x hx r hr i hi k hk))

private theorem xor_twice {w : Nat} (r : Transcript w) :
    Function.Involutive (fun a => H2Closure.FirstAssignment.offset a r) := by
  intro a
  funext j
  simp [H2Closure.FirstAssignment.offset]

private theorem xor_count {w : Nat} (r : Transcript w) (P : Transcript w → Prop) :
    eventCount _ (fun a => P (H2Closure.FirstAssignment.offset a r)) = eventCount _ P :=
  let f := fun a => H2Closure.FirstAssignment.offset a r
  eventCount_equiv (show Transcript w ≃ Transcript w from ⟨f, f, xor_twice r, xor_twice r⟩) P

/-- The affine view may correlate different occurrences. For one fixed
occurrence, varying the key visits each possible assignment exactly once. -/
theorem sampled_count (z : Index A n) :
    eventCount (Assignment A n) (fun a => (sampled A).covers a z) = eventCount _ (valid A z) := by
  simp only [covers, propose, sampled]
  exact xor_count _ _

def hits (R : Index A n → Prop) (a : Assignment A n) :=
  eventCount _ (fun z => R z ∧ (sampled A).covers a z)

/-- Reversing the summation counts all successful (key, occurrence)
pairs, including all satisfying assignments of each padded circuit. -/
theorem sampled_sum (R : Index A n → Prop) [DecidablePred R] :
    (∑ a, hits A R a) = ∑ z, if R z then eventCount _ (valid A z) else 0 := by
  let P := fun u : Assignment A n × Index A n => R u.2 ∧ (sampled A).covers u.1 u.2
  change (∑ a, eventCount _ (fun z => P (a, z))) = _
  rw [← eventCount_pair, ← eventCount_equiv (Equiv.prodComm _ _) P, eventCount_pair]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : R z
  · change eventCount (Assignment A n) (fun a => R z ∧ (sampled A).covers a z) = _
    simpa only [h, true_and, ite_true] using sampled_count A z
  · simp [P, h, eventCount]

theorem sampled_best (R : Index A n → Prop) [DecidablePred R] :
    ∃ a, (∑ z, if R z then eventCount _ (valid A z) else 0) ≤
      2 ^ width A (limit n) * hits A R a := by
  obtain ⟨a, _, best⟩ := Finset.exists_max_image Finset.univ (hits A R) Finset.univ_nonempty
  refine ⟨a, ?_⟩
  rw [← sampled_sum A R]
  exact (Finset.sum_le_sum fun x hx => best x hx).trans_eq (by simp [Assignment, Transcript])

theorem sampled_lower_bound (R : Index A n → Prop) (sat : ∀ z, R z → ∃ y, valid A z y) :
    ∃ a, eventCount _ R ≤ 2 ^ width A (limit n) * hits A R a := by
  classical
  obtain ⟨a, best⟩ := sampled_best A R
  refine ⟨a, le_trans ?_ best⟩
  rw [eventCount, Finset.card_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : R z
  · obtain ⟨y, hy⟩ := sat z h
    simp only [h, ite_true]
    apply Finset.card_pos.mpr
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  · simp [h]

/-- The density needed here is an average over the residual, so
individual queries may still have a unique satisfying assignment. -/
theorem sampled_rate (p : Nat)
    (dense : ∀ R : Index A n → Prop, (∀ z, R z → ∃ y, valid A z y) →
      Fintype.card (Sample A n) < scale A n * eventCount _ R →
      2 ^ width A (limit n) * eventCount _ R ≤ p *
        eventCount (Index A n × Assignment A n) (fun t => R t.1 ∧ valid A t.1 t.2)) :
    (sampled A).rate n p := by
  classical
  intro k _ bank large
  let R := (sampled A).leftOver bank
  obtain ⟨a, best⟩ := sampled_best A R
  refine ⟨a, ?_⟩
  have d := dense R (fun _ h => h.1) large
  rw [eventCount_pair (fun t : Index A n × Assignment A n => R t.1 ∧ valid A t.1 t.2)] at d
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ width A (limit n) by positivity)
  rw [mul_left_comm]
  refine d.trans (Nat.mul_le_mul_left p (le_trans ?_ best))
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : R z <;> simp [h, eventCount]

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search
