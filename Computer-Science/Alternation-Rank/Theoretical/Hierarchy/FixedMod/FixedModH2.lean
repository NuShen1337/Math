import Theoretical.Hierarchy.FixedMod.FixedModH2Advice
import Theoretical.Hierarchy.Advice.PublicProofTable
import Theoretical.Hierarchy.Advice.FixedCheckerTapes
import Theoretical.Hierarchy.Advice.PrefixFinder
import Theoretical.Hierarchy.Advice.PrefixSecondLevel
import Theoretical.Hierarchy.Toda.TodaRestartCollapse

namespace NPOracle.FixedModH2

open Polynomial (C X eval_add eval_mul eval_comp eval_C eval_X eval_one)
open TodaExistential.Timed PrefixSearch FixedModUniform FixedModField
  BitEmit BitOracleTime RawSATBatch SATQueryCertificate AdaptiveSATBlocks
  OracleDecision PaddedBatch

/-! ### General H2 `RestartSAT` step without requiring `parityLanguage` -/

theorem second_restart_general
    (hbatch : ∀ K, InPH K → InBPPNPBatch K)
    (hlower : ∀ K, InPH K → InSigmaTwo K) : H2Equalities := by
  have hsigma : InPH = InSigmaTwo :=
    funext fun K => propext ⟨hlower K, sigma_two_ph⟩
  have hpi : InPH = InPiTwo := by
    funext K
    refine propext ⟨fun hk => ?_, pi_two_ph⟩
    exact hlower _ (sat_bpp_in_ph (bpp_neg (bpp_np_iff_sat.mp (batch_upper (hbatch K hk)))))
  have hrestart : InPH = RestartSAT := by
    funext K
    refine propext ⟨fun hk => ?_, restart_ph⟩
    have alg := bpp_np_iff_sat.mp (batch_upper (hbatch K hk))
    obtain ⟨R, defn, verify, ph⟩ := SecondLevel.certificates (hlower _ (sat_bpp_in_ph (answer_bpp alg)))
    obtain ⟨T, hrun, hacc⟩ := Tester.amplified R (bpp_np_iff_sat.mp (batch_upper (hbatch _ ph)))
    obtain ⟨M, time, hfind⟩ := Loop.finds T R hrun (T.reliable R hacc defn)
    exact verify_candidate defn verify hfind
  have hbatEq : InPH = InBPPNPBatch :=
    funext fun K => propext ⟨hbatch K, fun h => sat_bpp_in_ph (bpp_np_iff_sat.mp (batch_upper h))⟩
  have hfullEq : InPH = InBPPNP :=
    funext fun K => propext ⟨fun h => batch_upper (hbatch K h),
      fun h => sat_bpp_in_ph (bpp_np_iff_sat.mp h)⟩
  exact ⟨hsigma, hsigma.symm.trans hpi, hpi.symm.trans hrestart,
    hrestart.symm.trans hbatEq, hbatEq.symm.trans hfullEq⟩

/-! ### Covering table for single-valued (`NPSV/poly`) advice via a `OneBatchChecker` -/

theorem oneBatchChecker_covering_single {O : List Bool → Prop}
    (K : OneBatchChecker O) (P : AdviceTable) (hok : P.Correct O)
    (hsingle : ∀ m a, NoConflictingAnswers (P.check m a)) :
    ∃ R : AdviceTable, R.Correct O ∧ ShiftBatch.Covering R O := by
  let copies (n : Nat) := coverCopies P K.cap n
  let pub (n : Nat) := coverPublicBits P K.coins K.cap n
  let prf (n : Nat) := coverProofBits P K.slots K.cap n
  let test (w : List Bool) (b : Bool) (t : Transcript (pub w.length))
      (u : Transcript (prf w.length)) : Bool :=
    let m := K.cap.eval w.length
    let pr1 := readPair (m := P.length m + P.proofSize.eval m)
      (n := copies w.length * (K.slots w.length * (1 + P.proofSize.eval m))) u
    let pr0 := readPair (m := P.length m) (n := P.proofSize.eval m) pr1.1
    let a : P.RowsAt m := pr0.1
    let yw : P.ProofAt m := pr0.2
    let runOk (i : Fin (copies w.length)) : Bool :=
      let ti : Transcript (K.coins w.length) := readTable t i
      let bi : Transcript (K.slots w.length) := fun j =>
        (readPair (m := 1) (n := P.proofSize.eval m) (readTable (readTable pr1.2 i) j)).1 0
      let qOk (j : Fin (K.slots w.length)) : Bool :=
        let yj : P.ProofAt m :=
          (readPair (m := 1) (n := P.proofSize.eval m) (readTable (readTable pr1.2 i) j)).2
        P.check m a (K.query w ti j) (bi j) yj
      (List.ofFn qOk).all id && K.post w ti b bi
    P.check m a w b yw && (List.ofFn runOk).all id
  have hcpClock : ∀ {X : Type} {s : X → List Bool} {n : X → Nat},
      Counts s n → Counts s (fun z => copies (n z)) ∧
        Counts s (fun z => P.length (K.cap.eval (n z))) ∧
        Counts s (fun z => P.proofSize.eval (K.cap.eval (n z))) := by
    intro X s n hn
    have hm := hn.eval K.cap
    have hlen : Counts s (fun z => P.length (K.cap.eval (n z))) :=
      (hm.add (Counts.constant s 1)).mul (hm.eval P.advice)
    exact ⟨(hlen.add hn).add (Counts.constant s 3), hlen, hm.eval P.proofSize⟩
  have hpub : Counts (id : List Bool → List Bool) (fun w => pub w.length) :=
    (hcpClock (Writes.input id).length).1.mul K.coinsClock
  have hprf : Counts (id : List Bool → List Bool) (fun w => prf w.length) := by
    obtain ⟨hcp, hlen, hps⟩ := hcpClock (Writes.input id).length
    exact (hlen.add hps).add (hcp.mul (K.slotsClock.mul ((Counts.constant _ 1).add hps)))
  refine ShiftBatch.covering_of_tests hpub hprf test ?_ ?_ ?_
  · intro X s w b t u hw hb ht hu
    have hn := hw.length
    have hm := hn.eval K.cap
    obtain ⟨hcp, hlen, hps⟩ := hcpClock hn
    have hkc := K.coinsClock.pull w hw
    have hks := K.slotsClock.pull w hw
    have hp1 := (Counts.constant s 1).add hps
    have hsp := hks.mul hp1
    obtain ⟨hpr0, hrest⟩ := Writes.blocks (n := fun z => copies (w z).length * (K.slots (w z).length * (1 + P.proofSize.eval (K.cap.eval (w z).length))))
      (hlen.add hps) hu
    obtain ⟨ha, hyw⟩ := Writes.blocks (n := fun z => P.proofSize.eval (K.cap.eval (w z).length)) hlen hpr0
    have hcw := P.check_writer hm _ ha hw hb _ hyw
    let C (z : X) := copies (w z).length
    let A1 := Rows C
    let s1 := rowInput s C
    have hti := Writes.subrow (m := fun z : A1 => C z.1) (hkc.row C) (ht.row C) Sigma.snd (Counts.column s C)
    have hri := Writes.subrow (m := fun z : A1 => C z.1) (hsp.row C) (hrest.row C) Sigma.snd (Counts.column s C)
    let S1 (z : A1) := K.slots (w z.1).length
    have hks1 : Counts s1 S1 := hks.row C
    have hrij := Writes.subrow (m := fun z : Rows S1 => S1 z.1) ((hp1.row C).row S1) (hri.row S1)
      Sigma.snd (Counts.column s1 S1)
    have hbl := Writes.blocks (m := fun _ : Rows S1 => 1)
      (n := fun z : Rows S1 => P.proofSize.eval (K.cap.eval (w z.1.1).length))
      (Counts.constant _ 1) hrij
    have hbij : Tests (rowInput s1 S1) (fun z : Rows S1 =>
        (readPair (m := 1) (n := P.proofSize.eval (K.cap.eval (w z.1.1).length))
          (readTable (readTable (readPair (u z.1.1)).2 z.1.2) z.2)).1 0) :=
      Tests.digit hbl.1 (fun _ => 0) (Counts.constant _ 0)
    have hbi := Writes.digits hks1 (fun (z : A1) (j : Fin (S1 z)) =>
        (readPair (m := 1) (n := P.proofSize.eval (K.cap.eval (w z.1).length))
          (readTable (readTable (readPair (u z.1)).2 z.2) j)).1 0) hbij
    have hqij : Writes (rowInput s1 S1) (fun z : Rows S1 =>
        K.query (w z.1.1) (readTable (t z.1.1) z.1.2) z.2) :=
      K.queryClock.pull (fun z : Rows S1 => ⟨⟨w z.1.1, readTable (t z.1.1) z.1.2⟩, z.2⟩)
        ((Counts.column s1 S1).unary.append (((hw.row C).row S1).pair (hti.row S1)))
    have hqok := P.check_writer ((hm.row C).row S1) _ ((ha.row C).row S1) hqij hbij _ hbl.2
    have hpost := FixedModField.tests_pull K.postClock (fun z : A1 =>
        ⟨w z.1, readTable (t z.1) z.2, b z.1, fun j =>
          (readPair (m := 1) (n := P.proofSize.eval (K.cap.eval (w z.1).length))
            (readTable (readTable (readPair (u z.1)).2 z.2) j)).1 0⟩)
      ((((hw.row C).pair hti)).pair ((hb.row C).append hbi))
    exact hcw.and (Tests.allBits hcp _ ((Tests.allBits hks1 _ hqok).and hpost))
  · intro w t
    let m := K.cap.eval w.length
    obtain ⟨a, ha⟩ := P.exists_exact hok m
    obtain ⟨yw, hyw⟩ := (ha w (K.wordBound w) (characteristic O w)).mpr rfl
    choose yq hyq using fun (i : Fin (copies w.length)) (j : Fin (K.slots w.length)) =>
      (ha (K.query w (readTable t i) j) (K.queryBound w (readTable t i) j)
        (characteristic O (K.query w (readTable t i) j))).mpr rfl
    let entry (i : Fin (copies w.length)) (j : Fin (K.slots w.length)) :
        Transcript (1 + P.proofSize.eval m) :=
      (Fin.appendEquiv (α := Bool) 1 (P.proofSize.eval m))
        (fun _ => characteristic O (K.query w (readTable t i) j), yq i j)
    let rowE (i : Fin (copies w.length)) :
        Transcript (K.slots w.length * (1 + P.proofSize.eval m)) :=
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)) (fun p => entry i p.1 p.2)
    let allE : Transcript (copies w.length * (K.slots w.length * (1 + P.proofSize.eval m))) :=
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)) (fun p => rowE p.1 p.2)
    let head : Transcript (P.length m + P.proofSize.eval m) :=
      Fin.appendEquiv (α := Bool) (P.length m) (P.proofSize.eval m) (a, yw)
    refine ⟨Fin.appendEquiv (α := Bool) (P.length m + P.proofSize.eval m)
        (copies w.length * (K.slots w.length * (1 + P.proofSize.eval m))) (head, allE), ?_⟩
    have hbi (i : Fin (copies w.length)) (j : Fin (K.slots w.length)) :
        (readPair (m := 1) (n := P.proofSize.eval m) (entry i j)).1 0 =
          characteristic O (K.query w (readTable t i) j) := rfl
    have hyi (i : Fin (copies w.length)) (j : Fin (K.slots w.length)) :
        (readPair (m := 1) (n := P.proofSize.eval m) (entry i j)).2 = yq i j := by
      funext s; simp [readPair, entry, Fin.appendEquiv]
    have hread (i : Fin (copies w.length)) (j : Fin (K.slots w.length)) :
        readTable (readTable allE i) j = entry i j := by
      funext k; dsimp only [readTable, allE, rowE]
      simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
    have hpr0 : readPair (m := P.length m) (n := P.proofSize.eval m) head = (a, yw) :=
      Prod.ext (funext fun _ => by simp [readPair, head, Fin.appendEquiv])
        (funext fun _ => by simp [readPair, head, Fin.appendEquiv])
    have hpr1 : readPair (m := P.length m + P.proofSize.eval m)
        (n := copies w.length * (K.slots w.length * (1 + P.proofSize.eval m)))
        (Fin.appendEquiv (α := Bool) (P.length m + P.proofSize.eval m)
          (copies w.length * (K.slots w.length * (1 + P.proofSize.eval m))) (head, allE)) = (head, allE) :=
      Prod.ext (funext fun _ => by simp [readPair, Fin.appendEquiv])
        (funext fun _ => by simp [readPair, Fin.appendEquiv])
    simp only [test, List.all_eq_true, List.mem_ofFn, id_eq,
      forall_exists_index, forall_apply_eq_imp_iff, Bool.and_eq_true]
    rw [hpr1, hpr0]
    exact ⟨hyw, fun i => ⟨fun j => by rw [hread, hbi, hyi]; exact hyq i j,
      by simp only [hread, hbi]; exact K.complete w (readTable t i)⟩⟩
  · intro n
    let m := K.cap.eval n
    let eW : {w : List Bool // w.length = n} ≃ Transcript n :=
      { toFun := fun w i => w.1.get (i.cast w.2.symm)
        invFun := fun x => ⟨List.ofFn x, List.length_ofFn⟩
        left_inv := fun w => Subtype.ext (by apply List.ext_getElem <;> simp [w.2])
        right_inv := fun x => funext fun i => by simp }
    let : Fintype {w : List Bool // w.length = n} := Fintype.ofEquiv _ eW.symm
    let I := P.RowsAt m × {w : List Bool // w.length = n} × Bool
    have hcard : Fintype.card I < 2 ^ copies n := by
      have hci : Fintype.card I = 2 ^ P.length m * (2 ^ n * 2) := by
        simp only [I, Fintype.card_prod, Fintype.card_congr eW, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      have hpow : 2 ^ P.length m * (2 ^ n * 2) = 2 ^ (P.length m + n + 1) := by ring
      rw [hci, hpow]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by dsimp only [copies, coverCopies, m]; omega)
    let badW (w : List Bool) (a : P.RowsAt (K.cap.eval w.length)) (b : Bool)
        (ti : Transcript (K.coins w.length)) : Prop :=
      b ≠ characteristic O w ∧
      (∃ yw, P.check (K.cap.eval w.length) a w b yw = true) ∧
      ∃ (bi : Transcript (K.slots w.length)) (yi : Fin (K.slots w.length) → P.ProofAt (K.cap.eval w.length)),
        (∀ j, P.check (K.cap.eval w.length) a (K.query w ti j) (bi j) (yi j) = true) ∧
        K.post w ti b bi = true
    let bad : ∀ {k : Nat}, P.RowsAt (K.cap.eval k) × {w : List Bool // w.length = k} × Bool →
        Transcript (K.coins k) → Prop :=
      fun ⟨a, ⟨w, ew⟩, b⟩ ti => badW w (ew.symm ▸ a) b (ew.symm ▸ ti)
    have hhalfW (w : List Bool) (a : P.RowsAt (K.cap.eval w.length)) (b : Bool) :
        2 * eventCount (Transcript (K.coins w.length)) (badW w a b) ≤
          Fintype.card (Transcript (K.coins w.length)) := by
      let cand := completedAnswer (P.check (K.cap.eval w.length) a)
      by_cases hex : b ≠ characteristic O w ∧ ∃ yw, P.check (K.cap.eval w.length) a w b yw = true
      · obtain ⟨hne, yw, hyw⟩ := hex
        have hcw : cand w = b := completed_answer_agrees (P.check _ a) (hsingle _ a) hyw
        have hsub (ti : Transcript (K.coins w.length)) (hb : badW w a b ti) :
            K.post w ti (cand w) (fun j => cand (K.query w ti j)) = true := by
          obtain ⟨_, _, bi, yi, hq, hp⟩ := hb
          have hbeq : bi = fun j => cand (K.query w ti j) := funext fun j =>
            (completed_answer_agrees (P.check _ a) (hsingle _ a) (hq j)).symm
          rw [hcw, ← hbeq]; exact hp
        have hs := K.sound cand w (hcw.symm ▸ hne)
        have hm' := eventCount_mono hsub
        omega
      · have h0 : eventCount (Transcript (K.coins w.length)) (badW w a b) = 0 := by
          rw [eventCount_card, Nat.card_eq_zero]
          left; exact ⟨fun ⟨ti, hti⟩ => hex ⟨hti.1, hti.2.1⟩⟩
        simp [h0]
    have hhalf (idx : I) : 2 * eventCount (Transcript (K.coins n)) (bad idx) ≤
        Fintype.card (Transcript (K.coins n)) := by
      obtain ⟨a, ⟨w, ew⟩, b⟩ := idx
      cases ew
      exact hhalfW w a b
    obtain ⟨ts, hts⟩ := fixed_tapes_avoid (copies n) hcard (bad (k := n)) hhalf
    let t : Transcript (pub n) := (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)) (fun p => ts p.1 p.2)
    refine ⟨t, fun w ew b u hu => ?_⟩
    subst ew
    by_contra hne
    let pr1 := readPair (m := P.length (K.cap.eval w.length) + P.proofSize.eval (K.cap.eval w.length))
      (n := copies w.length * (K.slots w.length * (1 + P.proofSize.eval (K.cap.eval w.length)))) u
    let pr0 := readPair (m := P.length (K.cap.eval w.length))
      (n := P.proofSize.eval (K.cap.eval w.length)) pr1.1
    obtain ⟨j, hnot⟩ := hts (pr0.1, ⟨w, rfl⟩, b)
    apply hnot
    simp only [test, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, id_eq,
      forall_exists_index, forall_apply_eq_imp_iff] at hu
    have hj := hu.2 j
    have hrt : readTable t j = ts j := funext fun k => by
      dsimp only [readTable, t]
      simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
    rw [hrt] at hj
    exact ⟨hne, ⟨pr0.2, hu.1⟩,
      fun s => (readPair (m := 1) (n := P.proofSize.eval (K.cap.eval w.length))
        (readTable (readTable pr1.2 j) s)).1 0,
      fun s => (readPair (m := 1) (n := P.proofSize.eval (K.cap.eval w.length))
        (readTable (readTable pr1.2 j) s)).2,
      hj.1, hj.2⟩

/-! ### Main fixed-modulus H1 and H2 hierarchy theorems (§11.7) -/

/-- Unconditional H1 equalities from `modLanguage q₀ ∈ BPP^NP_∥` for any fixed `q₀ ≥ 2`. -/
theorem fixed_mod_h1_unconditional (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) : H1Equalities :=
  fixed_mod_in_ph_batch q₀ hq h

/-- Class-level unconditional H1 equalities from `Mod_{q₀} P ⊆ BPP^NP_∥`. -/
theorem fixed_mod_h1_of_class (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : ∀ L, InModP q₀ L → InBPPNPBatch L) : H1Equalities :=
  fixed_mod_h1_unconditional q₀ hq (inBPPNPBatch_modLanguage_of_class h)

/-- Unconditional full H2 equalities under single-valued (`NPSV/poly`) advice
for a prime divisor `p ∣ q₀` (the valid Arvind–Köbler Theorem 23 regime). -/
theorem fixed_mod_h2_single_valued (q₀ p : Nat) (hq : 2 ≤ q₀) (hp : p.Prime) (_ : p ∣ q₀)
    (h : InBPPNPBatch (modLanguage q₀))
    (P : AdviceTable) (hok : P.Correct (modLanguage p))
    (hsingle : ∀ m a, NoConflictingAnswers (P.check m a)) : H2Equalities := by
  obtain ⟨K⟩ := modLanguage_oneBatchChecker p hp
  obtain ⟨R, hR, hcov⟩ := oneBatchChecker_covering_single K P hok hsingle
  refine second_restart_general (fun _ hL => fixed_mod_ph_to_batch hq h hL) fun L hL => ?_
  obtain ⟨B, hclk, hboth⟩ := fixed_mod_shift_batch p hp hL
  exact (ShiftBatch.two_sides hclk hboth hR hcov).1

/-- Full H2 equalities for arbitrary fixed `q₀ ≥ 2` given `modLanguage q₀ ∈ BPP^NP_∥`
and the general Arvind–Köbler `NPMV/poly` lowness hypothesis. -/
theorem fixed_mod_h2_equalities (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) (ak : AKLownessHypothesis) : H2Equalities := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : q₀ ≠ 1)
  have hmodp : InBPPNPBatch (modLanguage p) := inBPPNPBatch_of_dvd (by omega) hp.pos hd h
  have hadv : TwoSidedAdvice (modLanguage p) := fixed_mod_two_sided_advice p hp hmodp
  have hchk : UniformCheckable (modLanguage p) := modLanguage_checkable p hp
  exact second_restart_general (fun _ hL => fixed_mod_ph_to_batch hq h hL)
    fun L hL => ak (modLanguage p) hchk hadv L (fixed_mod_shift_batch p hp hL)

/-- Full H2 equalities taking the prime-modulus Arvind–Köbler hypothesis. -/
theorem fixed_mod_h2_equalities_prime_ak (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) (ak : PrimeAKLownessHypothesis) : H2Equalities := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : q₀ ≠ 1)
  have hmodp : InBPPNPBatch (modLanguage p) := inBPPNPBatch_of_dvd (by omega) hp.pos hd h
  exact second_restart_general (fun _ hL => fixed_mod_ph_to_batch hq h hL)
    fun L hL => ak p hp (modLanguage_checkable p hp)
      (fixed_mod_two_sided_advice p hp hmodp) L (fixed_mod_shift_batch p hp hL)

/-- Full H2 equalities taking the direct `ShiftBatch` lowness hypothesis. -/
theorem fixed_mod_h2_equalities_shift (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) (ak : ShiftAKLownessHypothesis) : H2Equalities := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : q₀ ≠ 1)
  have hmodp : InBPPNPBatch (modLanguage p) := inBPPNPBatch_of_dvd (by omega) hp.pos hd h
  exact second_restart_general (fun _ hL => fixed_mod_ph_to_batch hq h hL)
    fun L hL => ak p hp (fixed_mod_two_sided_advice p hp hmodp) L (fixed_mod_shift_batch p hp hL)

/-- Full H2 equalities taking the direct `PH ⊆ Σ₂^p` collapse hypothesis from
two-sided advice and uniform checkability of `modLanguage p`. -/
theorem fixed_mod_h2_equalities_ph (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) (ak : PHAKLownessHypothesis) : H2Equalities := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : q₀ ≠ 1)
  have hmodp : InBPPNPBatch (modLanguage p) := inBPPNPBatch_of_dvd (by omega) hp.pos hd h
  exact second_restart_general (fun _ hL => fixed_mod_ph_to_batch hq h hL)
    fun K hK => ak p hp (fixed_mod_two_sided_advice p hp hmodp) (modLanguage_checkable p hp) K hK

/-- Class-level full H2 equalities from `Mod_{q₀} P ⊆ BPP^NP_∥` for any fixed `q₀ ≥ 2`. -/
theorem fixed_mod_h2_equalities_of_class (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : ∀ L, InModP q₀ L → InBPPNPBatch L) (ak : AKLownessHypothesis) : H2Equalities :=
  fixed_mod_h2_equalities q₀ hq (inBPPNPBatch_modLanguage_of_class h) ak

/-- Class-level full H2 equalities taking the `PH ⊆ Σ₂^p` collapse hypothesis. -/
theorem fixed_mod_h2_equalities_of_class_ph (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : ∀ L, InModP q₀ L → InBPPNPBatch L) (ak : PHAKLownessHypothesis) : H2Equalities :=
  fixed_mod_h2_equalities_ph q₀ hq (inBPPNPBatch_modLanguage_of_class h) ak

end NPOracle.FixedModH2
