import Theoretical.Hierarchy.H2.H2AffineSATSearch

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {b w : Nat}

variable (A : PolynomialSATBatchDecision) {n : Nat}

private theorem trials_long (n : Nat) :
    ∃ k, trials A n = 2 * k ∧ 16 * (n + 1) ≤ k := by
  have pos : 0 < positions A n := by
    have hh : 0 < selectedParityFieldWidth n := by rw [selectedParityFieldWidth]; exact BinarySumCheckField.width_pos _ _
    unfold positions parityRepeats amplificationCopies parityErrorDenominator slots
    positivity
  refine ⟨2400 * (n + 1) * positions A n ^ 2, ?_, ?_⟩
  · unfold trials adviceTapeCount
    ring
  · exact (Nat.mul_le_mul_right _ (by decide : 16 ≤ 2400)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))

theorem tail {Ω : Type} [Fintype Ω] (bad : Ω → Prop)
    (h : 3 * eventCount Ω bad ≤ Fintype.card Ω) (n : Nat) :
    3 * 2 ^ n * eventCount (Fin (trials A n) → Ω) (fun u =>
      trials A n ≤ 2 * repetitionErrors bad u) ≤ Fintype.card (Fin (trials A n) → Ω) := by
  obtain ⟨k, eq, ge⟩ := trials_long A n
  rw [eq, Fintype.card_fun, Fintype.card_fin]
  simp only [Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  have prob := independent_majority_failure bad k h
  have bound : (3 : ℝ) * 2 ^ n * (8 / 9) ^ k ≤ 1 := by
    have h₁ := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 8/9) (by norm_num) ge
    rw [pow_mul] at h₁
    have h₂ := h₁.trans (pow_le_pow_left₀ (by positivity)
      (by norm_num : (8 / 9 : ℝ) ^ 16 ≤ 1 / 3) (n+1))
    calc
      _ ≤ 3 * 3 ^ n * (1/3 : ℝ) ^ (n+1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
          (by norm_num)) h₂ (by positivity) (by positivity)
      _ = 1 := by rw [← pow_succ', ← mul_pow]; norm_num
  have real := (mul_le_mul_of_nonneg_left prob (by positivity : 0 ≤ (3 : ℝ) * 2 ^ n)).trans
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) bound :
      (3 : ℝ) * 2 ^ n * ((8/9)^k * (Fintype.card Ω : ℝ) ^ (2*k)) ≤ (Fintype.card Ω : ℝ) ^ (2*k))
  exact_mod_cast real

def fails (pool : Pool A n b) (x : Transcript n) (tapes : Fin (trials A n) → Sample A n) :=
  trials A n ≤ 2 * repetitionErrors (fun u => vote A x u pool ≠ wordCircuitParity (List.ofFn x)) tapes

private theorem counts {k : Nat} (v : Transcript k) (g : Bool) :
    countBits (fun i => v i == g) + repetitionErrors (fun a => a ≠ g) v = k := by
  rw [countBits, List.sum_ofFn, repetitionErrors, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin k, (1 : Nat) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases v i <;> cases g <;> simp [indicator]
    _ = _ := by simp

theorem count_win {k : Nat} (v : Transcript k) (g : Bool)
    (ok : ¬ k ≤ 2 * repetitionErrors (fun a => a ≠ g) v) :
    decide (k < 2 * countBits v) = g ∧ k < 2 * countBits (fun i => v i == g) := by
  have hcount := counts v g
  have win : k < 2 * countBits (fun i => v i == g) := by omega
  refine ⟨?_, win⟩
  cases g
  · have e : repetitionErrors (fun a => a ≠ false) v = countBits v := by
      rw [countBits, List.sum_ofFn, repetitionErrors]
      exact Finset.sum_congr rfl fun i _ => by cases v i <;> simp [indicator]
    rw [e] at ok
    exact decide_eq_false (by omega)
  · apply decide_eq_true
    simpa using win

theorem good_response (x : Transcript n) (pool : Pool A n b) (row : Row A n)
    (ok : ¬ fails A pool x row.1) :
    majority A x row pool = wordCircuitParity (List.ofFn x) ∧
      (check A n x row (wordCircuitParity (List.ofFn x)) (response A x row pool) = true ↔
        row.2.val ≤ countBits (fun j : Fin (trials A n * positions A n) =>
          (response A x row pool).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) := by
  let v := fun i => vote A x (row.1 i) pool
  let g := wordCircuitParity (List.ofFn x)
  have eq : repetitionErrors (fun a => a ≠ g) v =
      repetitionErrors (fun u => vote A x u pool ≠ g) row.1 := by
    unfold repetitionErrors
    rfl
  have h := count_win v g (fun le => ok (by rw [eq] at le; exact le))
  exact ⟨h.1, (response_check A x row pool g).trans (and_iff_left h.2)⟩

/-- Conditional on the measured reference loss, one draw of all the
tapes suffices simultaneously for every input with probability ≥ 2/3. -/
theorem simultaneous (acc : Accurate A) (pool : Pool A n b)
    (small : 4 * loss A pool ≤ Fintype.card (Sample A n)) :
    3 * eventCount _ (fun tapes => ∃ x, fails A pool x tapes) ≤
      Fintype.card (Fin (trials A n) → Sample A n) := by
  let T := Fin (trials A n) → Sample A n
  have h (x : Transcript n) : 3 * 2 ^ n * eventCount T (fails A pool x) ≤ Fintype.card T := by
    have rate := vote_error A acc x pool
    have arith (a b c : Nat) (e : 100 * a ≤ b + 100 * c) (s : 4 * c ≤ b) :
        3 * a ≤ b := by omega
    exact tail A (fun u => vote A x u pool ≠ wordCircuitParity (List.ofFn x)) (arith _ _ _ rate small) n
  have card : Fintype.card (Transcript n) = 2 ^ n := by simp [Transcript]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ n by positivity)
  rw [← mul_assoc, mul_comm _ 3]
  refine (Nat.mul_le_mul_left _ (eventCount_union_fin (fails A pool))).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun x _ => h x)).trans_eq (by simp [card, T])

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue BitOracleCount H2Lowness
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search
open AdaptiveSATBlocks (readPair)

theorem deterministic_advice {L : List Bool → Prop} {len : Nat → Nat}
    (size : Counts (id : List Bool → List Bool) (fun w => len w.length))
    (f : (n : Nat) → Transcript n → Transcript (len n) → Bool)
    (timed : ∀ {X : Type} {s : X → List Bool} {n : X → Nat},
      Counts s n → ∀ (x : ∀ z, Transcript (n z)) (a : ∀ z, Transcript (len (n z))),
      Writes s (fun z => List.ofFn (x z)) → Writes s (fun z => List.ofFn (a z)) →
      Tests s (fun z => f (n z) (x z) (a z)))
    (works : ∀ n, ∃ a, ∀ x, f n x a = characteristic L (List.ofFn x)) : InNPSVPoly L := by
  obtain ⟨p, hp⟩ := unary_bound size
  obtain ⟨hx, ha, hg, _⟩ := parse (a := p.eval) (p := fun _ => 0)
  have hn : Counts (input (a := p.eval) (p := fun _ => 0)) Sigma.fst :=
    hx.length.same fun _ => List.length_ofFn
  have hl := size.pull (fun z : Data p.eval (fun _ => 0) => List.ofFn z.2.1) hx
  have hl' : Counts (input (a := p.eval) (p := fun _ => 0)) (fun z => len z.1) :=
    hl.same fun z => by simp
  have data := prefix_writer hl' (fun z => hp z.1) (fun z => z.2.2.1) ha
  obtain ⟨V, hV⟩ := (timed hn (fun z => z.2.1) _ hx data).beq hg
  have spec (n : Nat) (x : Transcript n) (r : Transcript (p.eval n)) (g : Bool) :
      V.generate (certificateInput (List.ofFn x) (List.ofFn r) g []) = [true] ↔
        f n x (padCoinPrefix (hp n) r) = g := by
    have hz := hV ⟨n, x, r, g, fun _ => false⟩
    change V.generate (certificateInput _ _ _ (List.ofFn (fun _ : Fin 0 => false))) =
      [f n x (padCoinPrefix (hp n) r) == g] at hz
    simp only [List.ofFn_zero] at hz
    rw [hz]
    simp
  let P : AdviceTable := ⟨p, 0, V⟩
  refine ⟨P, ?_, ?_⟩
  · intro n
    obtain ⟨a, ok⟩ := works n
    obtain ⟨r, hr⟩ := prefix_onto (hp n) a
    refine ⟨r, fun x g => ?_⟩
    have empty (y : Transcript (P.proofSize.eval n)) : List.ofFn y = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp [P]
    simp only [empty, P, spec, hr, ok, exists_const, eq_comm]
  · intro m a w yes no h
    by_cases hw : w.length ≤ m
    · let r := AdaptiveSATBlocks.readTable (m := m + 1) (n := p.eval m) a
        ⟨w.length, Nat.lt_succ_of_le hw⟩
      have le := nat_polynomial_eval_monotone p hw
      have he : (List.ofFn r).take (p.eval w.length) = List.ofFn (padCoinPrefix le r) := by
        apply List.ext_getElem
        · simp [min_eq_left le]
        · intro i left right
          rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
          rfl
      have both (g : Bool) (y : P.ProofAt m) : P.check m a w g y = true ↔
          f w.length w.get (padCoinPrefix (hp _) (padCoinPrefix le r)) = g := by
        have eq := spec w.length w.get (padCoinPrefix le r) g
        rw [List.ofFn_get] at eq
        simp only [AdviceTable.check, dite_eq_left hw, P, eval_zero, List.take_zero, decide_eq_true_eq]
        rw [← eq, ← he]
      exact Bool.eq_false_iff.mpr fun hh => (by decide : true ≠ false)
        (((both _ _).mp h).symm.trans ((both _ _).mp hh))
    · simp [AdviceTable.check, hw]

open RawParityWitnessVerifierTM

/-- A pool is fixed once per length. The single reference input tests
whole decoded field values, with the actual shared random tapes. -/
theorem npsv_of_reference_loss (A : PolynomialSATBatchDecision) (acc : Accurate A)
    (B : Polynomial Nat)
    (low : ∀ n, ∃ pool : Pool A n (B.eval n),
      4 * loss A pool ≤ Fintype.card (Sample A n)) :
    InNPSVPoly parityLanguage := by
  let d := fun n => B.eval n * width A (limit n)
  let size := fun n => rowBits A n + d n
  let eval (n : Nat) (x : Transcript n) (a : Transcript (size n)) :=
    let pair := readPair (m := rowBits A n) (n := d n) a
    majority A x (Decode.row A n pair.1) pair.2
  refine deterministic_advice (len := size) ?_ eval ?_ ?_
  · have hn := (Writes.input (id : List Bool → List Bool)).length
    exact (advice_size_writer A hn).1.add ((hn.eval B).mul (width_writer A (limit_writer hn)))
  · intro X s n hn x a hx ha
    obtain ⟨hr, hp⟩ := Writes.blocks (n := fun z => d (n z)) (advice_size_writer A hn).1 ha
    exact majority_writer A hn (hn.eval B) x hx _ hr _ hp
  · intro n
    obtain ⟨pool, hp⟩ := low n
    have ok := simultaneous A acc pool hp
    have ex : ∃ tapes, ∀ x, ¬ fails A pool x tapes := by
      by_contra! all
      have e : eventCount _ (fun tapes => ∃ x, fails A pool x tapes) =
          Fintype.card (Fin (trials A n) → Sample A n) := by simp [eventCount, all]
      rw [e] at ok
      have pos := Fintype.card_pos (α := Fin (trials A n) → Sample A n)
      omega
    obtain ⟨tapes, good⟩ := ex
    obtain ⟨row, hr⟩ := Decode.row_onto A n (tapes, 0)
    obtain ⟨a, ha⟩ := pair_onto_bits _ _ (row, pool)
    refine ⟨a, fun x => ?_⟩
    simp only [eval, ha, hr]
    apply (good_response A x pool (tapes, 0) (good x)).1.trans
    rw [Bool.eq_iff_iff]
    exact (@decide_eq_true_iff (parityLanguage (List.ofFn x)) (Classical.propDecidable _)).symm

theorem h2_of_reference_loss (h : InBPPNPBatch parityLanguage)
    (A : PolynomialSATBatchDecision) (acc : Accurate A) (B : Polynomial Nat)
    (low : ∀ n, ∃ pool : Pool A n (B.eval n),
      4 * loss A pool ≤ Fintype.card (Sample A n)) : H2Collapse :=
  h2_collapse_npsv h (npsv_of_reference_loss A acc B low)

end NPOracle.H2Closure
