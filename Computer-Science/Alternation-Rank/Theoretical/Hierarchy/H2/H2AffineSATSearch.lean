import Theoretical.Hierarchy.H2.H2ShiftFilter
import Theoretical.LocalCert.LocalCertAMAM
import Theoretical.Hierarchy.Advice.RawParityAffineMarginal

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {b w : Nat}

/-- Try a common list of assignments on the actual query, keeping the first success. -/
def hit (pool : Transcript (b * w)) (q : List Bool) : Bool :=
  decide (∃ i : Fin b, (paddedCircuit w q).eval (readTable pool i) = true)

def answer (pool : Transcript (b * w)) (q : List Bool) : Transcript w :=
  fun j => decide (∃ i : Fin b, (paddedCircuit w q).eval (readTable pool i) = true ∧
    (∀ l : Fin b, l < i → (paddedCircuit w q).eval (readTable pool l) ≠ true) ∧
    readTable pool i j = true)

theorem answer_valid (pool : Transcript (b * w)) (q : List Bool) (h : hit pool q = true) :
    (paddedCircuit w q).eval (answer pool q) = true := by
  let S := Finset.univ.filter fun i : Fin b => (paddedCircuit w q).eval (readTable pool i) = true
  have ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := of_decide_eq_true h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := S.min' ne
  have good := (Finset.mem_filter.mp (S.min'_mem ne)).2
  have least (l : Fin b) (hl : (paddedCircuit w q).eval (readTable pool l) = true) : i ≤ l :=
    S.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
  suffices answer pool q = readTable pool i by rw [this]; exact good
  funext j
  rw [Bool.eq_iff_iff, answer, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, first, hj⟩
    have eq : i = l := le_antisymm (least _ hl) (le_of_not_gt fun lt => first i lt good)
    exact eq.symm ▸ hj
  · exact fun hj => ⟨i, good, fun l lt hl => (not_le.mpr lt) (least l hl), hj⟩

variable (A : PolynomialSATBatchDecision) {n : Nat}

abbrev Pool (n b : Nat) := Transcript (b * width A (limit n))

def mask (x : Transcript n) (u : Sample A n) (pool : Pool A n b) :
    Transcript (positions A n) :=
  fun k => hit pool (occurrence A n x u k)

def response (x : Transcript n) (row : Row A n) (pool : Pool A n b) : Evidence A n :=
  (fun i => mask A x (row.1 i) pool, fun i k => answer pool (occurrence A n x (row.1 i) k))

def vote (x : Transcript n) (u : Sample A n) (pool : Pool A n b) : Bool :=
  prediction A n x u (mask A x u pool)

/-- All selected SAT assignments are valid. Only the count and the vote remain. -/
theorem response_check (x : Transcript n) (row : Row A n) (pool : Pool A n b) (g : Bool) :
    check A n x row g (response A x row pool) = true ↔
      row.2.val ≤ countBits (fun j : Fin (trials A n * positions A n) =>
        (response A x row pool).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) ∧
      trials A n < 2 * countBits (fun i => vote A x (row.1 i) pool == g) := by
  simp only [check, checkSATCertificates, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr (and_iff_right ?_) Iff.rfl
  rw [List.all_eq_true]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, id_eq, Bool.or_eq_true,
    Bool.not_eq_true', response, mask]
  intro j
  exact or_iff_not_imp_left.mpr fun h => answer_valid _ _ (Bool.eq_true_of_not_eq_false h)

section Clock

variable {X : Type} {s : X → List Bool} {B W : X → Nat}
    {qs : X → List Bool} {p : ∀ a, Transcript (B a * W a)}

theorem hit_writer (hb : Counts s B) (hw : Counts s W)
    (hp : Writes s (fun a => List.ofFn (p a))) (hq : Writes s qs)
    (le : ∀ a, (qs a).length ≤ W a) : Tests s (fun a => hit (p a) (qs a)) := by
  refine Tests.some hb (fun a i => (paddedCircuit (W a) (qs a)).eval (readTable (p a) i)) ?_
  have u := Writes.subrow (hw.row B) (bits := fun z => p z.1)
    (hp.row B) (fun z => z.2) (Counts.column s B)
  exact SATPorts.padded_writer (hq.row B) _ u (fun z => le z.1)

theorem answer_writer (hb : Counts s B) (hw : Counts s W)
    (hp : Writes s (fun a => List.ofFn (p a))) (hq : Writes s qs)
    (le : ∀ a, (qs a).length ≤ W a) :
    Writes s (fun a => List.ofFn (answer (p a) (qs a))) := by
  apply Writes.digits hw
  let K := fun z : Rows W => B z.1
  let good := fun a (i : Fin (B a)) => (paddedCircuit (W a) (qs a)).eval (readTable (p a) i)
  let test := fun (z : Rows W) (i : Fin (K z)) =>
    good z.1 i && !(decide (∃ l : Fin (K z), l < i ∧ good z.1 l = true)) &&
      readTable (p z.1) i z.2
  refine (Tests.some (hb.row W) test ?_).same ?_
  · have ci := Counts.column (rowInput s W) K
    have v := Writes.subrow ((hw.row W).row K) (bits := fun z => p z.1.1)
      ((hp.row W).row K) (fun z => z.2) ci
    have ok := SATPorts.padded_writer ((hq.row W).row K) _ v (fun z => le z.1.1)
    have digit := Tests.digit (f := fun z : Rows K => readTable (p z.1.1) z.2) v
      (fun z => z.1.2) ((Counts.column s W).row K)
    let L := fun z : Rows K => K z.1
    have cl := Counts.column (rowInput (rowInput s W) K) L
    have u := Writes.subrow (((hw.row W).row K).row L) (bits := fun z => p z.1.1.1)
      (((hp.row W).row K).row L) (fun z => z.2) cl
    have earlier := SATPorts.padded_writer (((hq.row W).row K).row L) _ u (fun z => le z.1.1.1)
    have found := Tests.some ((hb.row W).row K) (fun z l => decide (l < z.2) && good z.1.1 l)
      ((cl.lt (ci.row L)).and earlier)
    refine ((ok.and found.not).and digit).same fun z => ?_
    apply Bool.eq_iff_iff.mpr
    simp [test, good, K]
  · intro z
    simp [test, answer, good, and_assoc, not_exists, K]

variable {N : X → Nat}

theorem response_writer (hn : Counts s N) (hb : Counts s B)
    (x : ∀ z, Transcript (N z)) (hx : Writes s (fun z => List.ofFn (x z)))
    (r : ∀ z, Transcript (rowBits A (N z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (pool : ∀ z, Pool A (N z) (B z)) (hp : Writes s (fun z => List.ofFn (pool z)))
    (i : ∀ z, Fin (trials A (N z))) (hi : Counts s (fun z => (i z).val)) :
    Writes s (fun z => List.ofFn ((response A (x z) (Decode.row A (N z) (r z)) (pool z)).1 (i z))) ∧
    ∀ k : ∀ z, Fin (positions A (N z)), Counts s (fun z => (k z).val) →
      Writes s (fun z => List.ofFn ((response A (x z) (Decode.row A (N z) (r z)) (pool z)).2 (i z) (k z))) := by
  let q := fun z => positions A (N z)
  have hw := width_writer A (limit_writer hn)
  constructor
  · apply Writes.digits (positions_writer A hn)
    have u := occurrence_writer A (hn.row q) (fun z => x z.1) (hx.row q)
      (fun z => r z.1) (hr.row q) (fun z => i z.1) (hi.row q) (fun z => z.2) (Counts.column s q)
    exact hit_writer (hb.row q) (hw.row q) (hp.row q) u (fun _ => size A _ _ _ _)
  · intro k hk
    have u := occurrence_writer A hn x hx r hr i hi k hk
    exact answer_writer hb hw hp u (fun _ => size A _ _ _ _)

def majority (x : Transcript n) (row : Row A n) (pool : Pool A n b) : Bool :=
  decide (trials A n < 2 * countBits (fun i => vote A x (row.1 i) pool))

theorem majority_writer (hn : Counts s N) (hb : Counts s B)
    (x : ∀ z, Transcript (N z)) (hx : Writes s (fun z => List.ofFn (x z)))
    (r : ∀ z, Transcript (rowBits A (N z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (pool : ∀ z, Pool A (N z) (B z)) (hp : Writes s (fun z => List.ofFn (pool z))) :
    Tests s (fun z => majority A (x z) (Decode.row A (N z) (r z)) (pool z)) := by
  let t := fun z => trials A (N z)
  have ht := copies_writer A hn
  have hi := Counts.column s t
  have maskTime := (response_writer A (hn.row t) (hb.row t) (fun z => x z.1) (hx.row t)
    (fun z => r z.1) (hr.row t) (fun z => pool z.1) (hp.row t) (fun z => z.2) hi).1
  have v := prediction_writer A (hn.row t) (fun z => x z.1) (hx.row t)
    (fun z => r z.1) (hr.row t) (fun z => z.2) hi _ maskTime
  exact ht.lt ((Counts.constant _ 2).mul (Counts.bits ht
    (fun z i => vote A (x z) ((Decode.row A (N z) (r z)).1 i) (pool z)) v))

end Clock

def honest (x : Transcript n) (u : Sample A n) : Transcript (positions A n) :=
  fun k => circuitSATBit (paddedCircuit (width A (limit n)) (occurrence A n x u k))

/-- Disagreement is measured on a decoded field element. Errors in
individual SAT bits that leave the votes unchanged are harmless. -/
def miss (x : Transcript n) (pool : Pool A n b) (j : Fin (degree n + 1)) (u : Sample A n) :=
  samples A n x u (mask A x u pool) j ≠ samples A n x u (honest A x u) j

theorem point_perm (x : Transcript n) (j : Fin (degree n + 1)) :
    ∃ f : Dir n ≃ Dir n, ∀ d,
      f d = affinePointCode (UniformLine.modulus n) x (selectedParityNodes n j) d := by
  obtain ⟨m, eq, irr, _, nz⟩ := selected_parity_field n
  have same := Option.some.inj (eq.symm.trans (UniformLine.found n))
  subst m
  let M := UniformLine.modulus n
  let : Fact (Irreducible (monicCandidate (arity n) M)) := ⟨irr⟩
  obtain ⟨e, _, he, _⟩ := quotient_coordinates_exist M
  let v : Dir n ≃ (Fin n → Residue M) := Equiv.piCongrRight (fun _ => e)
  let a := selectedParityNodes n j
  have hn : e a ≠ 0 := by rw [he]; exact nz j
  have hh : 0 < arity n := by rw [arity, selectedParityFieldWidth]; exact BinarySumCheckField.width_pos _ _
  refine ⟨v.trans ((AffineSamples.linePoint (fun i => bit (x i)) (e a) hn).trans v.symm), ?_⟩
  intro d
  apply v.injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  funext i
  exact (affine_point_semantics M hh e he x a d i).symm

private theorem same_node (x y : Transcript n) (u v : Sample A n)
    (pool : Pool A n b) (j : Fin (degree n + 1)) (seed : u.2 = v.2)
    (point : affinePointCode (UniformLine.modulus n) x (selectedParityNodes n j) u.1 =
      affinePointCode (UniformLine.modulus n) y (selectedParityNodes n j) v.1) :
    miss A x pool j u ↔ miss A y pool j v := by
  have word (i : Fin (arity n)) : coordinate n x u.1 j i = coordinate n y v.1 j i := by
    unfold coordinate
    rw [point]
  have slot (k : Fin (arity n * block A n)) :
      occurrence A n x u (finProdFinEquiv (j, k)) = occurrence A n y v (finProdFinEquiv (j, k)) := by
    simp only [occurrence, Equiv.symm_apply_apply, word, seed]
  simp only [miss, samples, mask, honest, word, seed, slot]

theorem miss_transfer (x y : Transcript n) (pool : Pool A n b) (j : Fin (degree n + 1)) :
    eventCount _ (miss A x pool j) = eventCount _ (miss A y pool j) := by
  obtain ⟨f, hf⟩ := point_perm x j
  obtain ⟨g, hg⟩ := point_perm y j
  let e := Equiv.prodCongr (f.trans g.symm) (Equiv.refl (Random A n))
  rw [← eventCount_equiv e (miss A y pool j)]
  congr 1
  funext u
  apply propext
  apply same_node A x y u (e u) pool j rfl
  rw [← hf, ← hg]
  exact (g.apply_symm_apply (f u.1)).symm

open BinarySumCheckField

private theorem truth_bit {F : Type} [Field F] [CharP F 2] (x : Transcript n) :
    inputValue (parityConstraints n) (parityTailWidth n) (fun i => bit (R := F) (x i)) =
      bit (wordCircuitParity (List.ofFn x)) := by
  have h := fixed_topology_parity_extension (F := F) (List.ofFn x)
  rw [List.ofFn_get] at h
  unfold inputValue parityConstraints parityTailWidth
  rw [show List.ofFn (fun i => bit (R := F) (x i)) = (List.ofFn x).map (bit (R := F)) from
    (List.map_ofFn (f := x) (g := bit (R := F))).symm]
  let value (k : Nat) := SumCheck.partialSum (traceValue (parityGateCircuit k).constraints)
    ((List.ofFn x).map (bit (R := F))) (k + (parityGateCircuit k).gateCount)
  exact (congrArg value (show (List.ofFn x).length = n from List.length_ofFn)).symm.trans h

set_option maxHeartbeats 300000 in
theorem honest_error (acc : Accurate A) (x : Transcript n) :
    100 * eventCount _ (fun u : Sample A n =>
      prediction A n x u (honest A x u) ≠ wordCircuitParity (List.ofFn x)) ≤
        Fintype.card (Sample A n) := by
  classical
  obtain ⟨m, eq, irr, inj, nz⟩ := selected_parity_field n
  have same := Option.some.inj (eq.symm.trans (UniformLine.found n))
  subst m
  let M := UniformLine.modulus n
  let : Fact (Irreducible (monicCandidate (arity n) M)) := ⟨irr⟩
  let : CharP (Residue M) 2 := ((AdjoinRoot.of (monicCandidate _ M)).charP_iff_charP 2).mp inferInstance
  obtain ⟨e, coords, he, spec⟩ := quotient_coordinates_exist M
  let : Fintype (Residue M) := Fintype.ofEquiv _ e
  let nodes := e ∘ selectedParityNodes n
  let src := fun i => bit (R := Residue M) (x i)
  let sim := amplified A (limit n) n (arity n)
  let T := Random A n
  let budget := parityErrorDenominator n (arity n)
  let err := Fintype.card T / budget
  let f := fun (_ : Fin (degree n + 1)) (v : Fin n → Residue M) (r : T) =>
    pointSATResponse n M e sim v r (fun k => circuitSATBit (pointSATQueries n M e sim v r k))
  have hh : 0 < arity n := by rw [arity, selectedParityFieldWidth]; exact width_pos _ _
  have bound := affine_reconstruction_error (parityConstraints n) (parityTailWidth n)
    nodes (e.injective.comp inj) (fun j => by rw [show nodes j = quotientValue M _ from he _]; exact nz j)
    f (arity n * err) (fun _ v => point_sat_response_error_local n M hh e he coords spec sim err v
      (fun i => amplified_error A acc n _ hh _ (parity_coordinate_word_bound n M hh e he coords spec _ i))) src
  let iso : Sample A n ≃ (Fin n → Residue M) × T :=
    Equiv.prodCongr (Equiv.piCongrRight fun _ => e) (Equiv.refl T)
  have bound' := (eventCount_equiv iso (fun p =>
    recoverFromLine nodes f src p.1 p.2 ≠ inputValue (parityConstraints n) (parityTailWidth n) src)).trans_le bound
  refine (Nat.mul_le_mul_left 100 ((eventCount_mono ?_).trans bound')).trans ?_
  · intro u bad
    apply mt _ bad
    intro ok
    have hpt (j : Fin (degree n + 1)) (i : Fin n) :
        e.symm (src i + nodes j * e (u.1 i)) =
          affinePointCode M x (selectedParityNodes n j) u.1 i := by
      exact e.symm_apply_eq.mpr (affine_point_semantics M hh e he x (selectedParityNodes n j) u.1 i).symm
    have eval : (sampleInterpolation nodes (e ∘ samples A n x u (honest A x u))).eval 0 =
        bit (R := Residue M) (wordCircuitParity (List.ofFn x)) := by
      rw [← truth_bit x]
      apply Eq.trans _ ok
      change _ = (sampleInterpolation nodes
        (fun j => f j (fun i => src i + nodes j * e (u.1 i)) u.2)).eval 0
      suffices same : e ∘ samples A n x u (honest A x u) =
          fun j => f j (fun i => src i + nodes j * e (u.1 i)) u.2 by rw [same]
      funext j
      simp only [Function.comp_apply, f, pointSATResponse, pointSATQueries, hpt, samples, honest,
        coordinate, occurrence, Equiv.symm_apply_apply]
      simp only [votes, sim, amplified, RawSimulator.typed, RawSimulator.repeat, simulator,
        Equiv.symm_apply_apply, M]
      rfl
    have hc (a b : Coefficients (arity n)) : equalCodes a b = true ↔ a = b := by
      simp [equalCodes, List.all_eq_true, funext_iff]
    rw [Bool.eq_iff_iff, prediction, hc, ← (quotient_value_bijective M).injective.eq_iff,
      quotient_interpolate_value hh, quotient_zero, quotient_one hh]
    simp only [nodes, Function.comp_def, he] at eval
    rw [eval]
    cases wordCircuitParity (List.ofFn x) <;> simp [bit]
  · rw [Fintype.card_congr iso, Fintype.card_prod]
    have fit : 100 * (degree n + 1) * (arity n * err) ≤ Fintype.card T := by
      convert Nat.div_mul_le_self (Fintype.card T) budget using 1
      change _ = err * budget
      unfold budget parityErrorDenominator degree
      ac_rfl
    exact (show _ = Fintype.card (Fin n → Residue M) * (100 * (degree n + 1) * (arity n * err))
      from by unfold degree; ring).trans_le (Nat.mul_le_mul_left _ fit)

/-- Accounting at the reference word works even when all nodes reuse
the same simulator coins. No independence across nodes is used. -/
def loss (pool : Pool A n b) :=
  ∑ j : Fin (degree n + 1), eventCount _ (miss A (fun _ => true) pool j)

theorem vote_error (acc : Accurate A) (x : Transcript n) (pool : Pool A n b) :
    100 * eventCount _ (fun u => vote A x u pool ≠ wordCircuitParity (List.ofFn x)) ≤
      Fintype.card (Sample A n) + 100 * loss A pool := by
  classical
  let bad (u : Sample A n) := prediction A n x u (honest A x u) ≠ wordCircuitParity (List.ofFn x)
  let lost (u : Sample A n) := ∃ j, miss A x pool j u
  have union : eventCount _ lost ≤ loss A pool := by
    refine (eventCount_union_fin (miss A x pool)).trans ?_
    exact Finset.sum_le_sum fun j _ => (miss_transfer A x (fun _ => true) pool j).le
  have sub : eventCount _ (fun u => vote A x u pool ≠ wordCircuitParity (List.ofFn x)) ≤
      eventCount _ bad + eventCount _ lost := by
    refine le_trans (b := eventCount _ (fun u => bad u ∨ lost u)) (eventCount_mono ?_) ?_
    · intro u fail
      by_contra! neither
      have eq : samples A n x u (mask A x u pool) = samples A n x u (honest A x u) :=
        funext fun j => Classical.byContradiction fun h => neither.2 ⟨j, h⟩
      apply neither.1
      unfold vote prediction at fail
      rw [eq] at fail
      exact fail
    · simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => by
        by_cases h : bad u <;> by_cases h' : lost u <;> simp [h, h']
  have real := honest_error A acc x
  change 100 * eventCount _ bad ≤ _ at real
  omega

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search
