import Theoretical.Hierarchy.H2.H2LownessReplay
import Theoretical.Hierarchy.H2.H2LownessSelfRed
import Theoretical.Hierarchy.Advice.ParityPublicProof
import Theoretical.Hierarchy.Advice.UniformParityChallengeTime
import Theoretical.Hierarchy.Advice.UniformParityBlocks
import Theoretical.Hierarchy.Advice.TimedAdvice
import Theoretical.Hierarchy.Toda.TodaRestartCollapse

open scoped BigOperators

namespace NPOracle.H2Lowness

open Polynomial BitOracleTime BitOracleReplay BitEmit
  SATQueryCertificate RawSATBatch OracleDecision
  TodaExistential.Timed BitOracleCount BinaryResidue
  RawParityWitnessVerifierTM PrefixSearch
open BitQuerySubstitution (Returns TracedReturns observe)
open AdaptiveSATBlocks (readPair readTable)

section AKTheorem20

private theorem eventCount_union_fin {Ω I : Type} [Fintype Ω] [Fintype I] (P : I → Ω → Prop) :
    eventCount Ω (fun x => ∃ i, P i x) ≤ ∑ i, eventCount Ω (P i) := by
  classical
  let part (i : I) := @Finset.filter Ω (P i) (fun _ => Classical.propDecidable _) Finset.univ
  have h : @Finset.filter Ω (fun x => ∃ i, P i x) (fun _ => Classical.propDecidable _) Finset.univ =
      Finset.univ.biUnion part := by ext x; simp [part]
  unfold eventCount; rw [h]; exact Finset.card_biUnion_le

private theorem reindex_ev {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (P : Y → Prop) :
    eventCount X (fun x => P (e x)) = eventCount Y P := by
  rw [eventCount_card, eventCount_card]
  exact Nat.card_congr (e.subtypeEquiv (p := fun x => P (e x)) (q := P) (fun _ => Iff.rfl))

private theorem am_one_side_of_npsv {O : List Bool → Prop}
    (hchk : UniformCheckable O) (hnpsv : InNPSVPoly O) (b : Bool) :
    InAM (fun w => characteristic O w = b) := by
  classical
  obtain ⟨M₀, coins, time₀, htot, hcomp, hsound⟩ := hchk
  obtain ⟨P, ok, single⟩ := hnpsv
  let M : Machine := observe M₀ (fun o => o == some b)
  let T : Polynomial Nat := time₀ + 1
  let inLen : Polynomial Nat := 2 * X + 1 + coins
  let cap : Polynomial Nat := inLen + T * C (BitOracleRepeat.growth M)
  let mAt (n : Nat) := cap.eval n
  let dAt (n : Nat) := P.length (mAt n)
  let kAt (n : Nat) := 6 * (dAt n + 3)
  let twoK (n : Nat) := 2 * kAt n
  let stepLen (n : Nat) := T.eval n + T.eval n * P.proofSize.eval (mAt n)
  let cTot (n : Nat) := twoK n * coins.eval n
  let pTot (n : Nat) := dAt n + twoK n * stepLen n
  let idn := (Writes.input (id : List Bool → List Bool)).length
  have hm0 := idn.eval cap
  have hd0 : Counts (id : List Bool → List Bool) (fun w => dAt w.length) :=
    (hm0.add (Counts.constant _ 1)).mul (hm0.eval P.advice)
  have hk0 : Counts (id : List Bool → List Bool) (fun w => kAt w.length) :=
    (Counts.constant _ 6).mul (hd0.add (Counts.constant _ 3))
  have h2k0 := (Counts.constant _ 2).mul hk0
  have hst0 := (idn.eval T).add ((idn.eval T).mul (hm0.eval P.proofSize))
  obtain ⟨C, hC⟩ := unary_bound (f := cTot) (h2k0.mul (idn.eval coins))
  obtain ⟨Q, hQ⟩ := unary_bound (f := pTot) (hd0.add (h2k0.mul hst0))
  let trialOK (w : List Bool) (a : P.RowsAt (mAt w.length))
      (r : Transcript (coins.eval w.length)) (s : Transcript (stepLen w.length)) : Bool :=
    let sp := readPair (m := T.eval w.length) (n := T.eval w.length * P.proofSize.eval (mAt w.length)) s
    let inp := beforeInput w r
    traceCertified M P (mAt w.length) a (T.eval w.length) inp sp.1 sp.2 &&
      report M (replay M inp (List.ofFn sp.1))
  let verTest (w : List Bool) (r : Transcript (cTot w.length)) (y : Transcript (pTot w.length)) : Bool :=
    let sp := readPair (m := dAt w.length) (n := twoK w.length * stepLen w.length) y
    decide (kAt w.length < ∑ i : Fin (twoK w.length),
      if trialOK w sp.1 (readTable r i) (readTable sp.2 i) then 1 else 0)
  let Dom := Σ w : List Bool, Transcript (C.eval w.length) × Transcript (Q.eval w.length)
  let src (z : Dom) := frame (beforeInput z.1 z.2.1) (List.ofFn z.2.2)
  obtain ⟨hwr, hy⟩ := read_frame (s := src) (w := fun z => beforeInput z.1 z.2.1)
    (r := fun z => List.ofFn z.2.2) (Writes.input src)
  obtain ⟨hw, hr⟩ := read_frame (s := src) (w := fun z => z.1)
    (r := fun z => List.ofFn z.2.1) hwr
  have hm := hw.length.eval cap
  have hd : Counts src (fun z => dAt z.1.length) :=
    (hm.add (Counts.constant _ 1)).mul (hm.eval P.advice)
  have hk : Counts src (fun z => kAt z.1.length) :=
    (Counts.constant _ 6).mul (hd.add (Counts.constant _ 3))
  have h2k : Counts src (fun z => twoK z.1.length) := (Counts.constant _ 2).mul hk
  have hT := hw.length.eval T
  have hst : Counts src (fun z => stepLen z.1.length) := hT.add (hT.mul (hm.eval P.proofSize))
  have hc := hw.length.eval coins
  have hr' := prefix_writer (h2k.mul hc) (fun z => hC z.1.length) (fun z => z.2.1) hr
  have hy' := prefix_writer (hd.add (h2k.mul hst)) (fun z => hQ z.1.length) (fun z => z.2.2) hy
  obtain ⟨ha, hrows⟩ := Writes.blocks (n := fun z => twoK z.1.length * stepLen z.1.length) hd hy'
  let RK (z : Dom) := twoK z.1.length
  have htrial : Tests (rowInput src RK) (fun z =>
      trialOK z.1.1 (readPair (padCoinPrefix (hQ _) z.1.2.2)).1
        (readTable (padCoinPrefix (hC _) z.1.2.1) z.2)
        (readTable (readPair (padCoinPrefix (hQ _) z.1.2.2)).2 z.2)) := by
    have col := Counts.column src RK
    have hri := Writes.subrow (m := fun z : Rows RK => RK z.1) (hc.row RK) (hr'.row RK) (fun z => z.2) col
    have hsi := Writes.subrow (m := fun z : Rows RK => RK z.1) (hst.row RK) (hrows.row RK) (fun z => z.2) col
    obtain ⟨hans, hprf⟩ := Writes.blocks
      (n := fun z : Rows RK => T.eval z.1.1.length * P.proofSize.eval (mAt z.1.1.length))
      (hT.row RK) hsi
    have hinp := (hw.row RK).pair hri
    have hcert := traceCertified_writer M P (hm.row RK) _ (ha.row RK) (hT.row RK) hinp _ hans _ hprf
    have hrep := (Batch.result_writer M hinp hans true).eq fun _ => rfl
    exact hcert.and hrep
  obtain ⟨V, hV⟩ := hk.lt (h2k.filter
    (fun (z : Dom) (i : Fin (twoK z.1.length)) =>
      trialOK z.1 (readPair (padCoinPrefix (hQ _) z.2.2)).1
        (readTable (padCoinPrefix (hC _) z.2.1) i)
        (readTable (readPair (padCoinPrefix (hQ _) z.2.2)).2 i))
    htrial)
  refine ⟨V, C, Q, fun w => ?_⟩
  have hobs (A : List Bool → Bool) (r : Transcript (coins.eval w.length)) :
      ∃ out : Option Bool,
        Returns M₀ A (beforeInput w r) out.toList (time₀.eval w.length) ∧
        Returns M A (beforeInput w r) [out == some b] (T.eval w.length) := by
    obtain ⟨out, hout⟩ := htot A w r
    refine ⟨out, hout, ?_⟩
    have ho := hout.observe (fun o => o == some b)
    have hhead : out.toList.head? = out := by cases out <;> rfl
    rw [hhead] at ho
    simpa only [M, T, eval_add, eval_one] using ho
  have hpow_le : (8 / 9 : ℝ) ^ kAt w.length ≤ (1 / 2 : ℝ) ^ (dAt w.length + 3) := by
    rw [show kAt w.length = 6 * (dAt w.length + 3) from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2) _
  let eR : (Fin (twoK w.length) → Transcript (coins.eval w.length)) ≃ Transcript (cTot w.length) :=
    (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
  have hread_eR (rs : Fin (twoK w.length) → Transcript (coins.eval w.length)) (i : Fin (twoK w.length)) :
      readTable (eR rs) i = rs i := by funext j; simp [eR, readTable]
  have hacc_iff (r : Transcript (C.eval w.length)) :
      amAccepts V C Q w r ↔ ∃ y : Transcript (pTot w.length),
        verTest w (padCoinPrefix (hC w.length) r) y = true := by
    unfold amAccepts
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨padCoinPrefix (hQ w.length) y, ?_⟩
      have e := hV ⟨w, r, y⟩
      simp only [src] at e
      rw [e, List.cons.injEq] at hy
      exact hy.1
    · rintro ⟨y, hy⟩
      obtain ⟨y', rfl⟩ := prefix_onto (hQ w.length) y
      refine ⟨y', ?_⟩
      have e := hV ⟨w, r, y'⟩
      simp only [src] at e
      rw [e]
      exact congrArg (· :: []) hy
  constructor
  · intro hOw
    let bad (r : Transcript (coins.eval w.length)) : Prop :=
      ¬ Returns M (characteristic O) (beforeInput w r) [true] (T.eval w.length)
    have hbad : 3 * eventCount (Transcript (coins.eval w.length)) bad ≤
        Fintype.card (Transcript (coins.eval w.length)) := by
      refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)).trans (hcomp w)
      intro hok
      apply hr
      have ho := hok.observe (fun o => o == some b)
      simp only [List.head?_cons, hOw, BEq.rfl] at ho
      simpa only [M, T, eval_add, eval_one] using ho
    have hmaj := independent_majority_failure bad (kAt w.length) hbad
    obtain ⟨a, ha_ex⟩ := AdviceTable.exists_exact ok (mAt w.length)
    have hcov (r : Transcript (coins.eval w.length))
        (hr : Returns M (characteristic O) (beforeInput w r) [true] (T.eval w.length)) :
        ∃ s : Transcript (stepLen w.length), trialOK w a r s = true := by
      obtain ⟨d, ran, stop, out⟩ := hr
      obtain ⟨qs, k, hk_le, tr⟩ := TraceWithin.of_run M.queryAt ran
      have hqcov : ∀ q ∈ qs, ∃ ev, P.check (mAt w.length) a q (characteristic O q) ev = true := by
        intro q hq
        apply (ha_ex q _ _).mpr rfl
        have hl := query_len_le_of_trace tr hq
        have hin : (beforeInput w r).length = inLen.eval w.length := by
          simp only [beforeInput, frame, inLen, List.length_append, ThresholdEncoding.unary_length,
            List.length_ofFn, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]; omega
        rw [hin] at hl
        have hm := Nat.mul_le_mul_right (BitOracleRepeat.growth M) hk_le
        have hc : mAt w.length = inLen.eval w.length + T.eval w.length * BitOracleRepeat.growth M := by
          simp only [mAt, cap, eval_add, eval_mul, eval_C]
        omega
      obtain ⟨ans, prf, hcert, hrep⟩ := traceCertified_honest tr hk_le stop hqcov
      obtain ⟨s, hs⟩ := pair_onto_bits (T.eval w.length) _ (ans, prf)
      refine ⟨s, ?_⟩
      simp only [trialOK, hs, hcert, Bool.true_and, hrep, report, out]
      rfl
    have hfail_unpad : 3 * eventCount (Transcript (cTot w.length))
        (fun r => ¬ ∃ y, verTest w r y = true) ≤ Fintype.card (Transcript (cTot w.length)) := by
      rw [← reindex_ev eR, ← Fintype.card_congr eR]
      have hsub : ∀ rs : Fin (twoK w.length) → Transcript (coins.eval w.length),
          (¬ ∃ y, verTest w (eR rs) y = true) → kAt w.length ≤ repetitionErrors bad rs := by
        intro rs hno
        by_contra hlt
        have hlt' : repetitionErrors bad rs < kAt w.length := Nat.lt_of_not_ge hlt
        let pick (i : Fin (twoK w.length)) : Transcript (stepLen w.length) :=
          if h : ¬ bad (rs i) then (hcov (rs i) (not_not.mp h)).choose else fun _ => false
        obtain ⟨rows, hrows⟩ := table_onto_bits (twoK w.length) (stepLen w.length) pick
        obtain ⟨y, hy⟩ := pair_onto_bits (dAt w.length) _ (a, rows)
        apply hno
        refine ⟨y, ?_⟩
        simp only [verTest, hy, hrows, hread_eR, decide_eq_true_eq]
        have htot_sum : (∑ i : Fin (twoK w.length), if trialOK w a (rs i) (pick i) then 1 else 0) +
            repetitionErrors bad rs ≥ twoK w.length := by
          unfold repetitionErrors
          rw [← Finset.sum_add_distrib]
          calc _ ≥ ∑ _i : Fin (twoK w.length), (1 : Nat) := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hbi : bad (rs i)
                · simp [indicator, hbi]
                · have hpt : (if trialOK w a (rs i) (pick i) = true then 1 else 0) = 1 := by
                    have hp : pick i = (hcov (rs i) (not_not.mp hbi)).choose := by simp [pick, hbi]
                    rw [hp, (hcov (rs i) (not_not.mp hbi)).choose_spec]; rfl
                  rw [hpt]; simp [indicator, hbi]
            _ = _ := by simp
        change 2 * kAt w.length ≤ _ at htot_sum
        omega
      have hleR : (eventCount (Fin (twoK w.length) → Transcript (coins.eval w.length))
          (fun rs => ¬ ∃ y, verTest w (eR rs) y = true) : ℝ) ≤
          (1 / 2 : ℝ) ^ (dAt w.length + 3) *
            (Fintype.card (Transcript (coins.eval w.length)) : ℝ) ^ twoK w.length :=
        (Nat.cast_le.mpr (eventCount_mono hsub)).trans
          (hmaj.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity)))
      have hsmall : 3 * (1 / 2 : ℝ) ^ (dAt w.length + 3) ≤ 1 := by
        rw [pow_add]
        have h1 : (1 / 2 : ℝ) ^ dAt w.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
      have hcard : (Fintype.card (Fin (twoK w.length) → Transcript (coins.eval w.length)) : ℝ) =
          (Fintype.card (Transcript (coins.eval w.length)) : ℝ) ^ twoK w.length := by
        simp [Fintype.card_fin]
      have h3 : (3 : ℝ) * (eventCount (Fin (twoK w.length) → Transcript (coins.eval w.length))
          (fun rs => ¬ ∃ y, verTest w (eR rs) y = true) : ℝ) ≤
          (Fintype.card (Fin (twoK w.length) → Transcript (coins.eval w.length)) : ℝ) := by
        rw [hcard]
        set cR : ℝ := (Fintype.card (Transcript (coins.eval w.length)) : ℝ) ^ twoK w.length
        set pR : ℝ := (1 / 2 : ℝ) ^ (dAt w.length + 3)
        have hmul := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ cR by positivity)
        have h3l := mul_le_mul_of_nonneg_left hleR (show (0 : ℝ) ≤ 3 by norm_num)
        linarith only [hmul, h3l]
      exact_mod_cast h3
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)).trans
      (RandomQuery.prefix_bound (hC w.length) _ 3 hfail_unpad)
    exact fun h => hr ((hacc_iff r).mpr h)
  · intro hnOw
    have hfail_unpad : 3 * eventCount (Transcript (cTot w.length))
        (fun r => ∃ y, verTest w r y = true) ≤ Fintype.card (Transcript (cTot w.length)) := by
      rw [← reindex_ev eR, ← Fintype.card_congr eR]
      let goodA (a : P.RowsAt (mAt w.length)) (r : Transcript (coins.eval w.length)) : Prop :=
        Returns M (completedAnswer (P.check (mAt w.length) a)) (beforeInput w r) [true] (T.eval w.length)
      have hrateA (a : P.RowsAt (mAt w.length)) :
          3 * eventCount (Transcript (coins.eval w.length)) (goodA a) ≤
            Fintype.card (Transcript (coins.eval w.length)) := by
        refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)).trans
          (hsound (completedAnswer (P.check (mAt w.length) a)) w)
        obtain ⟨out, ho₀, ho⟩ := hobs (completedAnswer (P.check (mAt w.length) a)) r
        have eq := returns_unique ho hr
        simp only [List.cons.injEq, and_true, beq_iff_eq] at eq
        have hb : b = !characteristic O w := by
          dsimp only at hnOw; revert hnOw; cases characteristic O w <;> cases b <;> decide
        rwa [eq, hb] at ho₀
      have hsub : ∀ rs : Fin (twoK w.length) → Transcript (coins.eval w.length),
          (∃ y, verTest w (eR rs) y = true) →
          ∃ a : P.RowsAt (mAt w.length), kAt w.length ≤ repetitionErrors (goodA a) rs := by
        rintro rs ⟨y, hy⟩
        let sp := readPair (m := dAt w.length) (n := twoK w.length * stepLen w.length) y
        refine ⟨sp.1, ?_⟩
        simp only [verTest, hread_eR, decide_eq_true_eq] at hy
        refine hy.le.trans (Finset.sum_le_sum fun i _ => ?_)
        split
        · rename_i ht
          simp only [trialOK, Bool.and_eq_true] at ht
          obtain ⟨out, _, ho⟩ := hobs (completedAnswer (P.check (mAt w.length) sp.1)) (rs i)
          have hrep := traceCertified_report ho
            (fun q bit ev hev => (completed_answer_agrees _ (single (mAt w.length) sp.1) hev).symm)
            ht.1
          have heq : (out == some b) = true := hrep.symm.trans ht.2
          rw [heq] at ho
          have hga : goodA sp.1 (rs i) := ho
          simp [indicator, hga]
        · exact Nat.zero_le _
      have hunion := (eventCount_mono hsub).trans
        (eventCount_union_fin fun a : P.RowsAt (mAt w.length) =>
          fun rs : Fin (twoK w.length) → Transcript (coins.eval w.length) =>
            kAt w.length ≤ repetitionErrors (goodA a) rs)
      let N : ℝ := (Fintype.card (Transcript (coins.eval w.length)) : ℝ) ^ twoK w.length
      have hN0 : 0 ≤ N := by positivity
      have hsumR : (eventCount (Fin (twoK w.length) → Transcript (coins.eval w.length))
          (fun rs => ∃ y, verTest w (eR rs) y = true) : ℝ) ≤
          (2 : ℝ) ^ dAt w.length * ((1 / 2 : ℝ) ^ (dAt w.length + 3) * N) := by
        calc _ ≤ ∑ a : P.RowsAt (mAt w.length),
              (eventCount _ (fun rs => kAt w.length ≤ repetitionErrors (goodA a) rs) : ℝ) := by
              exact_mod_cast hunion
          _ ≤ ∑ _a : P.RowsAt (mAt w.length), (1 / 2 : ℝ) ^ (dAt w.length + 3) * N :=
              Finset.sum_le_sum fun a _ =>
                (independent_majority_failure (goodA a) (kAt w.length) (hrateA a)).trans
                  (mul_le_mul_of_nonneg_right hpow_le hN0)
          _ = _ := by
              simp [Finset.sum_const, AdviceTable.RowsAt, Transcript, dAt]
      have hcancel : (2 : ℝ) ^ dAt w.length * (1 / 2 : ℝ) ^ (dAt w.length + 3) = 1 / 8 := by
        rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
      have hcard : (Fintype.card (Fin (twoK w.length) → Transcript (coins.eval w.length)) : ℝ) = N := by
        simp [N, Fintype.card_fin]
      have h3 : (3 : ℝ) * (eventCount (Fin (twoK w.length) → Transcript (coins.eval w.length))
          (fun rs => ∃ y, verTest w (eR rs) y = true) : ℝ) ≤
          (Fintype.card (Fin (twoK w.length) → Transcript (coins.eval w.length)) : ℝ) := by
        rw [← mul_assoc, hcancel] at hsumR
        rw [hcard]
        linarith only [hsumR, hN0]
      exact_mod_cast h3
    exact (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => (hacc_iff r).mp hr)).trans
      (RandomQuery.prefix_bound (hC w.length) _ 3 hfail_unpad)

/-- Arvind–Köbler (JCSS 2002, Theorem 20): every uniformly checkable language
in `NPSV/poly` lies in `AM ∩ coAM`. -/
theorem npsv_checkable_am {O : List Bool → Prop}
    (hchk : UniformCheckable O) (hnpsv : InNPSVPoly O) : InAMInterCoAM O := by
  have h1 := am_one_side_of_npsv hchk hnpsv true
  have h0 := am_one_side_of_npsv hchk hnpsv false
  have e1 : (fun w => characteristic O w = true) = O :=
    funext fun w => propext (@decide_eq_true_iff (O w) (Classical.propDecidable _))
  have e0 : (fun w => characteristic O w = false) = fun w => ¬ O w :=
    funext fun w => propext (@decide_eq_false_iff_not (O w) (Classical.propDecidable _))
  rw [e1] at h1; rw [e0] at h0
  exact ⟨h1, h0⟩

/-- Arvind–Köbler (JCSS 2002, Theorem 20): every uniformly checkable language
in `NPSV/poly` is low for `Σ₂^p`. -/
theorem ak_thm20_low {O : List Bool → Prop}
    (hchk : UniformCheckable O) (hnpsv : InNPSVPoly O) : LowForSigmaTwo O :=
  am_inter_coam_low_sigma_two (npsv_checkable_am hchk hnpsv)

/-- Parity instantiation of AK02 Theorem 20 reusing `UniformCheck.restart_single`. -/
theorem parity_npsv_collapse (h : InBPPNPBatch parityLanguage)
    (hnpsv : InNPSVPoly parityLanguage) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := by
  obtain ⟨_, ok, single⟩ := hnpsv
  exact UniformCheck.restart_single h ok single

end AKTheorem20

section AKTheorem16

/-- Arvind–Köbler (JCSS 2002, Theorem 16): every word-decreasing self-reducible
language in `NPMV_t/poly` is low for `Σ₂^p`. -/
theorem ak_thm16_low {O : List Bool → Prop}
    (hsr : SelfReducible O) (htot : InNPMVtPoly O) : LowForSigmaTwo O := by
  obtain ⟨Msr, tsr, rank, hMsr⟩ := hsr
  obtain ⟨P, ok, total⟩ := htot
  intro L ⟨M, p, q, time, hL⟩
  let inLen : Polynomial Nat := 2 * (2 * X + 1 + p) + 1 + q
  let cap : Polynomial Nat := inLen + time * C (BitOracleRepeat.growth M)
  let mAt (n : Nat) := cap.eval n
  let ps (n : Nat) := P.proofSize.eval (mAt n)
  let tsrAt (n : Nat) := tsr.eval (mAt n)
  let refLen (n : Nat) := UniformCheck.refuterBits P (mAt n)
  let srLen (n : Nat) := (mAt n + 1) + (1 + (ps n + (tsrAt n + tsrAt n * ps n)))
  let mainLen (n : Nat) := q.eval n + (time.eval n + time.eval n * ps n)
  let first (n : Nat) := p.eval n + P.length (mAt n)
  let second (n : Nat) := refLen n + (srLen n + mainLen n)
  let srOK (n : Nat) (a : P.RowsAt (mAt n)) (z : Transcript (srLen n)) : Bool :=
    let p1 := readPair (m := mAt n + 1) (n := 1 + (ps n + (tsrAt n + tsrAt n * ps n))) z
    let p2 := readPair (m := 1) (n := ps n + (tsrAt n + tsrAt n * ps n)) p1.2
    let p3 := readPair (m := ps n) (n := tsrAt n + tsrAt n * ps n) p2.2
    let p4 := readPair (m := tsrAt n) (n := tsrAt n * ps n) p3.2
    let y := (PaddedBatch.Decode.address (mAt n) p1.1).val
    let by_ := p2.1 0
    !(P.check (mAt n) a y by_ p3.1 && traceCertified Msr P (mAt n) a (tsrAt n) y p4.1 p4.2) ||
      (report Msr (replay Msr y (List.ofFn p4.1)) == by_)
  let test (w : List Bool) (u : Transcript (first w.length)) (v : Transcript (second w.length)) : Bool :=
    let n := w.length
    let left := readPair (m := p.eval n) (n := P.length (mAt n)) u
    let r1 := readPair (m := refLen n) (n := srLen n + mainLen n) v
    let r2 := readPair (m := srLen n) (n := mainLen n) r1.2
    let r3 := readPair (m := q.eval n) (n := time.eval n + time.eval n * ps n) r2.2
    let r4 := readPair (m := time.eval n) (n := time.eval n * ps n) r3.2
    let inp := beforeInput (beforeInput w left.1) r3.1
    UniformCheck.noConflict P (mAt n) left.2 r1.1 &&
      srOK n left.2 r2.1 &&
      (!(traceCertified M P (mAt n) left.2 (time.eval n) inp r4.1 r4.2) ||
        report M (replay M inp (List.ofFn r4.1)))
  let idn := (Writes.input (id : List Bool → List Bool)).length
  have hm0 := idn.eval cap
  have hps0 := hm0.eval P.proofSize
  have htsr0 := hm0.eval tsr
  have hfirst : Counts (id : List Bool → List Bool) (fun w => first w.length) :=
    (idn.eval p).add ((hm0.add (Counts.constant _ 1)).mul (hm0.eval P.advice))
  have href0 : Counts (id : List Bool → List Bool) (fun w => refLen w.length) :=
    (hm0.add (Counts.constant _ 1)).add (hps0.add hps0)
  have hsr0 : Counts (id : List Bool → List Bool) (fun w => srLen w.length) :=
    (hm0.add (Counts.constant _ 1)).add ((Counts.constant _ 1).add
      (hps0.add (htsr0.add (htsr0.mul hps0))))
  have hmain0 : Counts (id : List Bool → List Bool) (fun w => mainLen w.length) :=
    (idn.eval q).add ((idn.eval time).add ((idn.eval time).mul hps0))
  refine UniformTwo.padded hfirst (href0.add (hsr0.add hmain0)) test ?_ ?_
  · intro X s w u v hw hu hv
    have hm := hw.length.eval cap
    have hps := hm.eval P.proofSize
    have htsr := hm.eval tsr
    have hT := hw.length.eval time
    have href : Counts s (fun z => refLen (w z).length) :=
      (hm.add (Counts.constant _ 1)).add (hps.add hps)
    have hsrl : Counts s (fun z => srLen (w z).length) :=
      (hm.add (Counts.constant _ 1)).add ((Counts.constant _ 1).add
        (hps.add (htsr.add (htsr.mul hps))))
    obtain ⟨hx, ha⟩ := Writes.blocks (n := fun z => P.length (mAt (w z).length)) (hw.length.eval p) hu
    obtain ⟨hv1, hvr1⟩ := Writes.blocks (n := fun z => srLen (w z).length + mainLen (w z).length) href hv
    obtain ⟨hv2, hvr2⟩ := Writes.blocks (n := fun z => mainLen (w z).length) hsrl hvr1
    obtain ⟨hvy, hvr3⟩ := Writes.blocks (n := fun z => time.eval (w z).length + time.eval (w z).length * ps (w z).length)
      (hw.length.eval q) hvr2
    obtain ⟨hans, hprf⟩ := Writes.blocks (n := fun z => time.eval (w z).length * ps (w z).length) hT hvr3
    have hc1 := UniformCheck.challenge_writer P hm _ ha _ hv1
    obtain ⟨hp1, hpr1⟩ := Writes.blocks (n := fun z => 1 + (ps (w z).length + (tsrAt (w z).length + tsrAt (w z).length * ps (w z).length)))
      (hm.add (Counts.constant _ 1)) hv2
    obtain ⟨hp2, hpr2⟩ := Writes.blocks (n := fun z => ps (w z).length + (tsrAt (w z).length + tsrAt (w z).length * ps (w z).length))
      (Counts.constant _ 1) hpr1
    obtain ⟨hp3, hpr3⟩ := Writes.blocks (n := fun z => tsrAt (w z).length + tsrAt (w z).length * ps (w z).length) hps hpr2
    obtain ⟨hp4, hpr4⟩ := Writes.blocks (n := fun z => tsrAt (w z).length * ps (w z).length) htsr hpr3
    have hyw := UniformCheck.address_writer hm _ hp1
    have hby := Tests.digit hp2 (fun _ => 0) (Counts.constant _ 0)
    have hsr_chk := P.check_writer hm _ ha hyw hby _ hp3
    have hsr_tr := traceCertified_writer Msr P hm _ ha htsr hyw _ hp4 _ hpr4
    have hsr_rep : Tests s (fun z =>
        report Msr (replay Msr (PaddedBatch.Decode.address (mAt (w z).length)
            (readPair (readPair (readPair (v z)).2).1).1).val
          (List.ofFn (readPair (readPair (readPair (readPair (readPair (readPair (v z)).2).1).2).2).2).1))) :=
      (Batch.result_writer Msr hyw hp4 true).eq fun _ => rfl
    have hsr_eq : Tests s (fun z =>
        (report Msr (replay Msr (PaddedBatch.Decode.address (mAt (w z).length)
            (readPair (readPair (readPair (v z)).2).1).1).val
          (List.ofFn (readPair (readPair (readPair (readPair (readPair (readPair (v z)).2).1).2).2).2).1))) ==
          (readPair (readPair (readPair (readPair (v z)).2).1).2).1 0) :=
      (hsr_rep.xor hby).not.eq fun z => by
        have hxb : ∀ x y : Bool, (!(x ^^ y)) = (x == y) := by decide
        exact congrArg (· :: []) (hxb _ _)
    have hc2 := (hsr_chk.and hsr_tr).not.or hsr_eq
    have hinp := (hw.pair hx).pair hvy
    have hc3 := (traceCertified_writer M P hm _ ha hT hinp _ hans _ hprf).not.or
      ((Batch.result_writer M hinp hans true).eq fun _ => rfl)
    exact (hc1.and hc2).and hc3
  · intro w
    rw [(hL w).2]
    let n := w.length
    have hsound_of_exact (a : P.RowsAt (mAt n)) (ha : P.Exact O (mAt n) a) :
        ∀ z b ev, P.check (mAt n) a z b ev = true → b = characteristic O z := by
      intro z b ev hev
      have fit : z.length ≤ mAt n := by by_contra hlt; simp [AdviceTable.check, hlt] at hev
      exact (ha z fit b).mp ⟨ev, hev⟩
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha⟩ := AdviceTable.exists_exact ok (mAt n)
      obtain ⟨u, hu⟩ := pair_onto_bits (p.eval n) (P.length (mAt n)) (x, a)
      refine ⟨u, fun v => ?_⟩
      simp only [test, hu, Bool.and_eq_true]
      refine ⟨⟨(UniformCheck.noConflict_iff P (mAt n) a).mpr ha.strong _, ?_⟩, ?_⟩
      · dsimp only [srOK]
        rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.eq_false_iff,
          Bool.eq_false_iff, ← not_and_or, ← imp_iff_not_or]
        rintro ⟨h1, h2⟩
        set y := (PaddedBatch.Decode.address (mAt n) (readPair (readPair (readPair v).2).1).1).val
        have hylen : y.length ≤ mAt n := (PaddedBatch.Decode.address (mAt n) _).property
        obtain ⟨qs, htr, _⟩ := hMsr y
        have hret := (returns_of_traced htr).weaken (nat_polynomial_eval_monotone tsr hylen)
        have hrep := traceCertified_report hret (hsound_of_exact a ha) h2
        have hb := hsound_of_exact a ha _ _ _ h1
        simp [hrep, hb]
      · rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ← imp_iff_not_or]
        exact traceCertified_report (hx _) (hsound_of_exact a ha)
    · rintro ⟨u, hu⟩
      let x := (readPair (m := p.eval n) (n := P.length (mAt n)) u).1
      let a := (readPair (m := p.eval n) (n := P.length (mAt n)) u).2
      have hu_parts : ∀ v1 v2 (v3 : Transcript (mainLen n)),
          let r3 := readPair (m := q.eval n) (n := time.eval n + time.eval n * ps n) v3
          let r4 := readPair (m := time.eval n) (n := time.eval n * ps n) r3.2
          UniformCheck.noConflict P (mAt n) a v1 = true ∧
          srOK n a v2 = true ∧
          (!(traceCertified M P (mAt n) a (time.eval n)
              (beforeInput (beforeInput w x) r3.1) r4.1 r4.2) ||
            report M (replay M (beforeInput (beforeInput w x) r3.1)
              (List.ofFn r4.1))) = true := by
        intro v1 v2 v3
        obtain ⟨r2, hr2⟩ := pair_onto_bits (srLen n) (mainLen n) (v2, v3)
        obtain ⟨v, hv⟩ := pair_onto_bits (refLen n) (srLen n + mainLen n) (v1, r2)
        have h := hu v
        dsimp only [test] at h
        rw [hv, hr2, Bool.and_eq_true, Bool.and_eq_true] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      have hstrong : NoConflictingAnswers (P.check (mAt n) a) :=
        (UniformCheck.noConflict_iff P (mAt n) a).mp fun v1 => (hu_parts v1 (fun _ => false) (fun _ => false)).1
      have hsound_a : ∀ (r : Nat) (y : List Bool), rank y = r → y.length ≤ mAt n →
          ∀ (by_ : Bool) (py : P.ProofAt (mAt n)), P.check (mAt n) a y by_ py = true →
            by_ = characteristic O y := by
        intro r
        induction r using Nat.strong_induction_on with
        | h r ih =>
          intro y hr hylen by_ py hpy
          obtain ⟨qs, ⟨d, ⟨k, hk, tr⟩, stop, out⟩, hdec⟩ := hMsr y
          have hk' : k ≤ tsrAt n := hk.trans (nat_polynomial_eval_monotone tsr hylen)
          have hcov : ∀ z ∈ qs, ∃ ev, P.check (mAt n) a z (characteristic O z) ev = true := by
            intro z hz
            obtain ⟨hzlen, hzrk⟩ := hdec z hz
            obtain ⟨bz, ez, hez⟩ := total (mAt n) a z (hzlen.trans hylen)
            have hbeq := ih (rank z) (hr ▸ hzrk) z rfl (hzlen.trans hylen) bz ez hez
            exact ⟨ez, hbeq ▸ hez⟩
          obtain ⟨ans, prf, hcert, hrep⟩ := traceCertified_honest tr hk' stop hcov
          obtain ⟨ycode, hycode⟩ := PaddedBatch.Decode.address_onto (mAt n) ⟨y, hylen⟩
          obtain ⟨p4, hp4⟩ := pair_onto_bits (tsrAt n) (tsrAt n * ps n) (ans, prf)
          obtain ⟨p3, hp3⟩ := pair_onto_bits (ps n) _ (py, p4)
          obtain ⟨p2, hp2⟩ := pair_onto_bits 1 _ (fun _ => by_, p3)
          obtain ⟨v2, hv2⟩ := pair_onto_bits (mAt n + 1) _ (ycode, p2)
          have hsr_ok := (hu_parts (fun _ => false) v2 (fun _ => false)).2.1
          dsimp only [srOK] at hsr_ok
          rw [hv2, hp2, hp3, hp4, hycode] at hsr_ok
          change (!(P.check (mAt n) a y by_ py &&
              traceCertified Msr P (mAt n) a (tsrAt n) y ans prf) ||
            (report Msr (replay Msr y (List.ofFn ans)) == by_)) = true at hsr_ok
          rw [hpy, hcert, hrep, report, out] at hsr_ok
          exact (beq_iff_eq.mp (by simpa using hsr_ok)).symm
      have ha_cov : ∀ z, z.length ≤ mAt n → ∃ ev, P.check (mAt n) a z (characteristic O z) ev = true := by
        intro z hz
        obtain ⟨bz, ez, hez⟩ := total (mAt n) a z hz
        exact ⟨ez, hsound_a (rank z) z rfl hz bz ez hez ▸ hez⟩
      refine ⟨x, fun y => ?_⟩
      obtain ⟨b, ⟨d, ran, stop, out⟩⟩ := (hL w).1 x y
      obtain ⟨qs, k, hk, tr⟩ := TraceWithin.of_run M.queryAt ran
      have hcov : ∀ z ∈ qs, ∃ ev, P.check (mAt n) a z (characteristic O z) ev = true := by
        intro z hz
        apply ha_cov z
        have hl := query_len_le_of_trace tr hz
        have hin : (beforeInput (beforeInput w x) y).length = inLen.eval n := by
          simp only [beforeInput, frame, inLen, List.length_append, ThresholdEncoding.unary_length,
            List.length_ofFn, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, n]; omega
        rw [hin] at hl
        have hm := Nat.mul_le_mul_right (BitOracleRepeat.growth M) hk
        have hc : mAt n = inLen.eval n + time.eval n * BitOracleRepeat.growth M := by
          simp only [mAt, cap, eval_add, eval_mul, eval_C]
        exact hl.trans ((Nat.add_le_add_left hm _).trans_eq hc.symm)
      obtain ⟨ans, prf, hcert, hrep⟩ := traceCertified_honest tr hk stop hcov
      obtain ⟨r4, hr4⟩ := pair_onto_bits (time.eval n) (time.eval n * ps n) (ans, prf)
      obtain ⟨v3, hv3⟩ := pair_onto_bits (q.eval n) _ (y, r4)
      have hm_ok := (hu_parts (fun _ => false) (fun _ => false) v3).2.2
      rw [hv3, hr4] at hm_ok
      change (!(traceCertified M P (mAt n) a (time.eval n) (beforeInput (beforeInput w x) y) ans prf) ||
        report M (replay M (beforeInput (beforeInput w x) y) (List.ofFn ans))) = true at hm_ok
      rw [hcert, hrep, report, out] at hm_ok
      have hb : b = true := by simpa using hm_ok
      subst hb
      exact ⟨d, ran, stop, out⟩

/-- Parity instantiation of AK02 Theorem 16 via Shannon-expansion
self-reducibility (`parity_self_reducible`). -/
theorem parity_npmvt_collapse (h : InBPPNPBatch parityLanguage)
    (htot : InNPMVtPoly parityLanguage) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP :=
  second_restart h fun _ hl => ak_thm16_low parity_self_reducible htot _ (ph_in_sigma_two_oracle_parity hl)

end AKTheorem16

section AK02Page18Analysis

/-- Every language in `NP/poly ∩ coNP/poly` admits an `AdviceTable` for which
the all-zero advice string is *safe* (non-conflicting) yet *empty* (accepts no
certificate for either bit on any input). -/
theorem twoSided_has_safe_empty (O : List Bool → Prop) (h : TwoSidedAdvice O) :
    ∃ P : AdviceTable, P.Correct O ∧
      ∀ m : Nat, SafeAdvice P m (fun _ => false) ∧
        ∀ (w : List Bool) (b : Bool) (y : P.ProofAt m), P.check m (fun _ => false) w b y = false := by
  obtain ⟨P₀, ok₀⟩ := AdviceTable.obtain_table h
  let Dom := Σ w : List Bool, List Bool × Bool × List Bool
  let src (z : Dom) := certificateInput z.1 z.2.1 z.2.2.1 z.2.2.2
  obtain ⟨hw, rest⟩ := read_frame (s := src) (w := Sigma.fst)
    (r := fun z => frame z.2.1 (z.2.2.1 :: z.2.2.2)) (Writes.input src)
  obtain ⟨hrow, tail⟩ := read_frame (s := src) (w := fun z => z.2.1)
    (r := fun z => z.2.2.1 :: z.2.2.2) rest
  have hinner := (hw.pair ((hrow.drop (Counts.constant _ 1)).pair tail)).map
    (g := P₀.verifier.generate) ⟨P₀.verifier, rfl⟩
  obtain ⟨V, hV⟩ := hrow.head.and (hinner.equalWord (Writes.fixed _ [true]))
  let P : AdviceTable := ⟨P₀.advice + 1, P₀.proofSize, V⟩
  refine ⟨P, ?_, ?_⟩
  · intro n
    obtain ⟨row₀, hrow₀⟩ := ok₀ n
    let row : Transcript ((P₀.advice + 1).eval n) := fun i =>
      if h0 : i.val = 0 then true
      else row₀ ⟨i.val - 1, by have := i.isLt; simp only [eval_add, eval_one] at this; omega⟩
    have hofFn : List.ofFn row = true :: List.ofFn row₀ := by
      apply List.ext_getElem
      · simp [eval_add, eval_one]
      · intro i hi _
        cases i with
        | zero => simp [row]
        | succ i => simp [row]
    refine ⟨row, fun x b => ?_⟩
    rw [← hrow₀ x b]
    refine exists_congr fun ev => ?_
    have e := hV ⟨List.ofFn x, List.ofFn row, b, List.ofFn ev⟩
    simp only [src, hofFn, List.headD_cons, List.drop_succ_cons, List.drop_zero, Bool.true_and, P] at e ⊢
    rw [e]; simp [certificateInput]
  · intro m
    have hempty : ∀ (w : List Bool) (b : Bool) (y : P.ProofAt m),
        P.check m (fun _ => false) w b y = false := by
      intro w b y
      unfold AdviceTable.check
      split
      · rename_i fit
        let row := readTable (m := m + 1) (n := P.advice.eval m)
          (fun _ : Fin ((m + 1) * P.advice.eval m) => false) ⟨w.length, Nat.lt_succ_of_le fit⟩
        have hr0 : ((List.ofFn row).take (P.advice.eval w.length)).headD false = false := by
          have hlen : 0 < ((List.ofFn row).take (P.advice.eval w.length)).length := by
            simp only [List.length_take, List.length_ofFn, P, eval_add, eval_one]; omega
          cases ht : (List.ofFn row).take (P.advice.eval w.length) with
          | nil => rw [ht] at hlen; cases hlen
          | cons hd tl =>
            have hget : ((List.ofFn row).take (P.advice.eval w.length))[0]'hlen = hd := by simp [ht]
            rw [List.getElem_take, List.getElem_ofFn] at hget
            simp [← hget, row, readTable]
        have e := hV ⟨w, (List.ofFn row).take (P.advice.eval w.length), b,
          (List.ofFn y).take (P.proofSize.eval w.length)⟩
        simp only [src, hr0, Bool.false_and] at e
        change decide (V.generate _ = [true]) = false
        erw [e]; decide
      · rfl
    exact ⟨(fun w yes no hyes => by rw [hempty] at hyes; cases hyes), hempty⟩

/-- Quantifying AK02's p. 18 Claim (intended `∃ z` soundness) over all safe
advice tables collapses `A` to advice-free `AM ∩ coAM` (with perfect
completeness) whenever the all-zero table is safe. -/
theorem ak02_claim_forces_advice_free_am_perfect {P : AdviceTable} {A : List Bool → Prop}
    (hcl : AK02Page18Claim P A) (hsafe : ∀ m, SafeAdvice P m (fun _ => false)) :
    InAMInterCoAMPerfect A := by
  obtain ⟨B, C, zLen, rLen, hBC⟩ := hcl
  let Dom := Σ w : List Bool, Transcript (rLen.eval w.length) × Transcript (zLen.eval w.length)
  let src (x : Dom) := frame (beforeInput x.1 x.2.1) (List.ofFn x.2.2)
  have hex (G : Generator) : ∃ W : Generator, ∀ (w : List Bool) (r : Transcript (rLen.eval w.length))
      (z : Transcript (zLen.eval w.length)),
      W.generate (frame (beforeInput w r) (List.ofFn z)) =
        G.generate (frame w (frame (List.ofFn (fun _ : Fin (P.length w.length) => false))
          (frame (List.ofFn z) (List.ofFn r)))) := by
    obtain ⟨hwr, hz⟩ := read_frame (s := src) (w := fun x => beforeInput x.1 x.2.1)
      (r := fun x => List.ofFn x.2.2) (Writes.input src)
    obtain ⟨hw, hr⟩ := read_frame (s := src) (w := fun x => x.1)
      (r := fun x => List.ofFn x.2.1) hwr
    have haLen : Counts src (fun x => P.length x.1.length) :=
      (hw.length.add (Counts.constant _ 1)).mul (hw.length.eval P.advice)
    have ha : Writes src (fun x => List.ofFn (fun _ : Fin (P.length x.1.length) => false)) :=
      (Batch.false_writer haLen).eq fun x => by apply List.ext_getElem <;> simp
    obtain ⟨W, hW⟩ := (hw.pair (ha.pair (hz.pair hr))).map (g := G.generate) ⟨G, rfl⟩
    exact ⟨W, fun w r z => hW ⟨w, r, z⟩⟩
  obtain ⟨WB, hWB⟩ := hex B
  obtain ⟨WC, hWC⟩ := hex C
  refine ⟨⟨WB, rLen, zLen, fun w => ?_⟩, ⟨WC, rLen, zLen, fun w => ?_⟩⟩
  · obtain ⟨hY, hN⟩ := hBC w.length w le_rfl (fun _ => false) (hsafe w.length)
    refine ⟨fun hAw r => ?_, fun hnAw => ?_⟩
    · obtain ⟨z, hz⟩ := (hY hAw).1 r; exact ⟨z, (hWB w r z).trans hz⟩
    · refine (le_of_eq (congrArg (4 * ·) (congrArg (eventCount _) (funext fun r => propext
        (exists_congr fun z => by rw [hWB w r z]))))).trans (hN hnAw).2
  · obtain ⟨hY, hN⟩ := hBC w.length w le_rfl (fun _ => false) (hsafe w.length)
    refine ⟨fun hnAw r => ?_, fun hnnAw => ?_⟩
    · obtain ⟨z, hz⟩ := (hN hnAw).1 r; exact ⟨z, (hWC w r z).trans hz⟩
    · refine (le_of_eq (congrArg (4 * ·) (congrArg (eventCount _) (funext fun r => propext
        (exists_congr fun z => by rw [hWC w r z]))))).trans (hY (not_not.mp hnnAw)).2

theorem ak02_claim_forces_advice_free_am {P : AdviceTable} {A : List Bool → Prop}
    (hcl : AK02Page18Claim P A) (hsafe : ∀ m, SafeAdvice P m (fun _ => false)) :
    InAMInterCoAM A :=
  let ⟨h1, h0⟩ := ak02_claim_forces_advice_free_am_perfect hcl hsafe
  ⟨am_perfect_to_am h1, am_perfect_to_am h0⟩

/-- The literal `∀ z` soundness quantifier printed in AK02 p. 18 holds trivially
for EVERY `P` and EVERY language `A` (by outputting `z 0`), confirming it is a
typo for `∃ z`. -/
theorem ak02_claim_literal_trivial (P : AdviceTable) (A : List Bool → Prop) :
    AK02Page18ClaimLiteral P A := by
  let Dom := List Bool × List Bool × List Bool × List Bool
  let src (x : Dom) := frame x.1 (frame x.2.1 (frame x.2.2.1 x.2.2.2))
  obtain ⟨_, r1⟩ := read_frame (s := src) (w := fun x => x.1)
    (r := fun x => frame x.2.1 (frame x.2.2.1 x.2.2.2)) (Writes.input src)
  obtain ⟨_, r2⟩ := read_frame (s := src) (w := fun x => x.2.1)
    (r := fun x => frame x.2.2.1 x.2.2.2) r1
  obtain ⟨hz, _⟩ := read_frame (s := src) (w := fun x => x.2.2.1)
    (r := fun x => x.2.2.2) r2
  obtain ⟨G, hG⟩ := hz.head
  have htrue (m : Nat) (y : List Bool) (a : P.RowsAt m) :
      ∀ r : Transcript ((0 : Polynomial Nat).eval m),
        ∃ z : Transcript ((1 : Polynomial Nat).eval m),
          G.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true] := by
    intro r
    refine ⟨fun _ => true, ?_⟩
    have e := hG (y, List.ofFn a, List.ofFn (fun _ : Fin ((1 : Polynomial Nat).eval m) => true),
      List.ofFn r)
    rw [e]; simp [List.ofFn_succ]
  have hfalse (m : Nat) (y : List Bool) (a : P.RowsAt m) :
      4 * eventCount (Transcript ((0 : Polynomial Nat).eval m)) (fun r =>
        ∀ z : Transcript ((1 : Polynomial Nat).eval m),
          G.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) ≤
        Fintype.card (Transcript ((0 : Polynomial Nat).eval m)) := by
    have hempty : (fun r : Transcript ((0 : Polynomial Nat).eval m) =>
        ∀ z : Transcript ((1 : Polynomial Nat).eval m),
          G.generate (frame y (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) = [true]) =
        fun _ => False := by
      funext r; apply propext; refine iff_false_intro fun hall => ?_
      have hz0 := hall (fun _ => false)
      have e := hG (y, List.ofFn a, List.ofFn (fun _ : Fin ((1 : Polynomial Nat).eval m) => false),
        List.ofFn r)
      rw [e] at hz0; simp [List.ofFn_succ] at hz0
    rw [hempty]; simp [eventCount]
  exact ⟨G, G, 1, 0, fun m y _ a _ => ⟨fun _ => ⟨htrue m y a, hfalse m y a⟩,
    fun _ => ⟨htrue m y a, hfalse m y a⟩⟩⟩

/-- On any safe empty advice table `a₀`, Lemma 19's `MAM` checker-simulation
protocol accepts on zero random tapes (for any decision tree making at least
one query, any `traceCertified` run with at least one query, any protocol
checking `P.check m a₀ w b cert`, and the parity checker `UniformCheck.matrix`),
directly contradicting `Pr = 1` in AK02's p. 18 Claim. -/
theorem ak02_lemma19_zero_on_empty_advice {P : AdviceTable} {m : Nat} {a₀ : P.RowsAt m}
    (hempty : ∀ (w : List Bool) (b : Bool) (y : P.ProofAt m), P.check m a₀ w b y = false) :
    (∀ (q : List Bool) (next : Bool → OracleDecision (List Bool) Bool) (v : Bool),
      ¬ CertifiedOutput (P.check m a₀) (.ask q next) v) ∧
    (∀ (M : Machine) (T : Nat) (input : List Bool) (ans : Transcript T)
      (proofs : Transcript (T * P.proofSize.eval m)),
      (∃ j : Fin T, (M.queryAt (replay M input ((List.ofFn ans).take j.val))).isSome = true) →
      traceCertified M P m a₀ T input ans proofs = false) ∧
    (∀ (w : List Bool) (b : Bool) (rLen : Nat) (Q : Transcript rLen → Prop),
      eventCount (Transcript rLen) (fun r => (∃ y, P.check m a₀ w b y = true) ∧ Q r) = 0) ∧
    (∀ (w : List Bool) (b : Bool),
      eventCount (Transcript (UniformCheck.publicBits P m w.length))
        (fun t => ∃ u,
          (readPair (m := P.length m) (n := P.proofSize.eval m +
            UniformCheck.copies P m w.length * UniformCheck.pathLength P m w.length) u).1 = a₀ ∧
          ∀ v, UniformCheck.matrix P m w b t u v = true) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q next v ⟨tr, htr⟩
    cases tr with
    | nil => cases htr
    | cons hd tl => simp [checkTranscript, hempty] at htr
  · intro M T input ans proofs ⟨j, hj⟩
    apply Bool.eq_false_iff.mpr
    intro hc
    have h := traceCertified_iff.mp hc j hj
    rw [hempty] at h; cases h
  · intro w b rLen Q
    have h : (fun r => (∃ y, P.check m a₀ w b y = true) ∧ Q r) = fun _ => False :=
      funext fun _ => propext (iff_false_intro fun ⟨⟨y, hy⟩, _⟩ => by rw [hempty] at hy; cases hy)
    rw [h]; simp [eventCount]
  · intro w b
    have h : (fun t => ∃ u,
        (readPair (m := P.length m) (n := P.proofSize.eval m +
          UniformCheck.copies P m w.length * UniformCheck.pathLength P m w.length) u).1 = a₀ ∧
        ∀ v, UniformCheck.matrix P m w b t u v = true) = fun _ => False := by
      funext t; apply propext; refine iff_false_intro ?_
      rintro ⟨u, ha, hall⟩
      have h0 := hall (fun _ => false)
      simp only [UniformCheck.matrix, ha, hempty, Bool.false_and] at h0
      cases h0
    rw [h]; simp [eventCount]

/-- Zero acceptance count directly refutes perfect completeness (`∀ r, Q r`). -/
theorem zero_count_refutes_perfect {rLen : Nat} {Q : Transcript rLen → Prop}
    (hz : eventCount (Transcript rLen) Q = 0) : ¬ ∀ r, Q r := by
  intro hall
  have h : eventCount (Transcript rLen) Q = Fintype.card (Transcript rLen) := by
    classical simp [eventCount, hall]
  rw [hz] at h
  exact (Fintype.card_pos (α := Transcript rLen)).ne' h.symm

end AK02Page18Analysis

/-- Conditional collapse of `PH` to `Σ₂^p` from single-batch parity, parameterized
explicitly by `ArvindKoblerNPMVLowness` (no custom `axiom`). -/
theorem arvind_kobler_implies_parity_ph_sigma_two
    (hak : ArvindKoblerNPMVLowness) (h : InBPPNPBatch parityLanguage) :
    ∀ L : List Bool → Prop, InPH L → InSigmaTwo L :=
  fun _ hl => hak parityLanguage parity_uniform_checkable
    (PaddedBatch.Uniform.two_sided h) _ (ph_in_sigma_two_oracle_parity hl)

end NPOracle.H2Lowness
