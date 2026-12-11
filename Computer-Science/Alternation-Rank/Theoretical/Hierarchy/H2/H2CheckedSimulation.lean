import Theoretical.Hierarchy.H2.H2CertifiedCheck
import Theoretical.Semantic.SemanticGraphPH

namespace NPOracle.H2Lowness

open Polynomial BitOracleTime BitOracleReplay BitEmit SATQueryCertificate
  RawSATBatch OracleDecision TodaExistential.Timed BitOracleCount BinaryResidue
  RawParityWitnessVerifierTM
open BitQuerySubstitution (Returns)
open AdaptiveSATBlocks (readPair readTable)

namespace CertifiedCheck

noncomputable section
variable {O : List Bool → Prop} (K : Checker O) (P : AdviceTable)

def bound (n : Nat) := n + (cap K).eval n

def challenge (n : Nat) :=
  UniformCheck.refuterBits P (bound K n) + (n + 1 + tapeSize K n)

def response (n : Nat) :=
  1 + (P.proofSize.eval (bound K n) + fgmProof (K.coins.eval n) (sizeAt K P n (bound K n)))

theorem coins_le {i n : Nat} (h : i ≤ n) : tapeSize K i ≤ tapeSize K n := by
  have hc := nat_polynomial_eval_monotone K.coins h
  unfold tapeSize fgmCoins fgmR fgmT fgmD fgmK
  gcongr

theorem proof_le {i n m : Nat} (h : i ≤ n) :
    fgmProof (K.coins.eval i) (sizeAt K P i m) ≤ fgmProof (K.coins.eval n) (sizeAt K P n m) := by
  have hc := nat_polynomial_eval_monotone K.coins h
  have ht := nat_polynomial_eval_monotone K.time h
  unfold fgmProof fgmR fgmT fgmD fgmK sizeAt
  gcongr

def audit (n : Nat) (a : P.RowsAt (bound K n)) (u : Transcript (challenge K P n))
    (z : Transcript (response K P n)) : Bool :=
  let m := bound K n
  let f := readPair (m := UniformCheck.refuterBits P m) (n := n + 1 + tapeSize K n) u
  let g := readPair (m := n + 1) (n := tapeSize K n) f.2
  let q := PaddedBatch.Decode.address n g.1
  let l := fgmProof (K.coins.eval n) (sizeAt K P n m)
  let h := readPair (m := 1) (n := P.proofSize.eval m + l) z
  let j := readPair (m := P.proofSize.eval m) (n := l) h.2
  UniformCheck.noConflict P m a f.1 &&
    (P.check m a q.val (h.1 0) j.1 &&
      amplified K P false q.val (h.1 0) a (padCoinPrefix (coins_le K q.property) g.2)
        (padCoinPrefix (proof_le K P q.property) j.2))

theorem audit_complete {n : Nat} {a : P.RowsAt (bound K n)}
    (ha : P.Exact O _ a) (u : Transcript (challenge K P n)) :
    ∃ z, audit K P n a u z = true := by
  let m := bound K n
  let f := readPair (m := UniformCheck.refuterBits P m) (n := n + 1 + tapeSize K n) u
  let g := readPair (m := n + 1) (n := tapeSize K n) f.2
  let q := PaddedBatch.Decode.address n g.1
  have hq := q.property
  have fit : q.val.length ≤ m := hq.trans (Nat.le_add_right _ _)
  have hcap : (cap K).eval q.val.length ≤ m :=
    (nat_polynomial_eval_monotone _ hq).trans (Nat.le_add_left _ _)
  obtain ⟨e, he⟩ := (ha q.val fit _).mpr rfl
  obtain ⟨z, hz⟩ := exact_complete K P hcap ha (padCoinPrefix (coins_le K hq) g.2)
  obtain ⟨zp, hzp⟩ := prefix_onto (proof_le K P (m := m) hq) z
  obtain ⟨j, hj⟩ := pair_onto_bits _ _ (e, zp)
  obtain ⟨y, hy⟩ := pair_onto_bits 1 _ (fun _ => characteristic O q.val, j)
  refine ⟨y, ?_⟩
  simp only [audit, hy, hj, (UniformCheck.noConflict_iff P _ a).mpr ha.strong, Bool.true_and]
  rw [Bool.and_eq_true]
  exact ⟨he, by rw [← hzp] at hz; exact hz⟩

theorem audit_exact {n : Nat} {a : P.RowsAt (bound K n)}
    (pass : ∀ u, ∃ z, audit K P n a u z = true) :
    ∀ w : List Bool, w.length ≤ n → ∀ b, (∃ e, P.check _ a w b e = true) ↔ b = characteristic O w := by
  let m := bound K n
  have safe : SafeAdvice P m a := by
    apply (UniformCheck.noConflict_iff P m a).mp
    intro v
    obtain ⟨u, hu⟩ := pair_onto_bits _ (n + 1 + tapeSize K n) (v, fun _ => false)
    obtain ⟨z, hz⟩ := pass u
    simp only [audit, hu, Bool.and_eq_true] at hz
    exact hz.1
  intro w hw
  obtain ⟨idx, hi⟩ := PaddedBatch.Decode.address_onto n ⟨w, hw⟩
  let b := completedAnswer (P.check m a) w
  have all (s : Transcript (tapeSize K w.length)) :
      (∃ e, P.check m a w b e = true) ∧ ∃ y, amplified K P false w b a s y = true := by
    obtain ⟨sp, hsp⟩ := prefix_onto (coins_le K hw) s
    obtain ⟨g, hg⟩ := pair_onto_bits _ _ (idx, sp)
    obtain ⟨u, hu⟩ := pair_onto_bits (UniformCheck.refuterBits P m) _ (fun _ => false, g)
    obtain ⟨z, hz⟩ := pass u
    simp only [audit, Bool.and_eq_true] at hz
    let q := PaddedBatch.Decode.address n (readPair (readPair u).2).1
    have hq : q = ⟨w, hw⟩ := by simp only [q, hu, hg, hi]
    have aux : ∃ c, (∃ e, P.check m a q.val c e = true) ∧ ∃ y,
        amplified K P false q.val c a (padCoinPrefix (coins_le K q.property) sp) y = true := by
      refine ⟨_, ⟨_, hz.2.1⟩, ?_⟩
      have hs : sp = (readPair (readPair u).2).2 := by simp only [hu, hg]
      rw [hs]
      exact ⟨_, hz.2.2⟩
    rw [hq] at aux
    obtain ⟨c, ⟨e, he⟩, hy⟩ := aux
    rw [← hsp]
    have eq := completed_answer_agrees _ safe he
    unfold b
    rw [eq]
    exact ⟨⟨_, he⟩, hy⟩
  have hb : b = characteristic O w := by
    by_contra hn
    have hbad := safe_sound K P safe hn
    have hsum : eventCount (Transcript (tapeSize K w.length))
        (fun s => ∃ y, amplified K P false w b a s y = true) =
        Fintype.card (Transcript (tapeSize K w.length)) := by
      classical
      simp [eventCount, fun s => (all s).2]
    unfold tapeSize at hsum
    rw [hsum] at hbad
    have hp := Fintype.card_pos (α := Transcript (tapeSize K w.length))
    change 4 * Fintype.card (Transcript (tapeSize K w.length)) ≤
      Fintype.card (Transcript (tapeSize K w.length)) at hbad
    omega
  intro c
  constructor
  · rintro ⟨e, he⟩
    exact (completed_answer_agrees _ safe he).symm.trans hb
  · intro hc
    rw [hc, ← hb]
    exact (all (fun _ => false)).1

theorem sizes {X : Type} {s : X → List Bool} {n : X → Nat} (hn : Counts s n) :
    Counts s (fun x => bound K (n x)) ∧ Counts s (fun x => challenge K P (n x)) ∧
    Counts s (fun x => response K P (n x)) := by
  have hm := hn.add (hn.eval (cap K))
  have hp := hm.eval P.proofSize
  have ht := hn.eval K.time
  obtain ⟨hr, hz⟩ := fgm_counts (hn.eval K.coins) (ht.add (ht.mul hp))
  have one := Counts.constant s 1
  exact ⟨hm, ((hm.add one).add (hp.add hp)).add ((hn.add one).add hr),
    one.add (hp.add hz)⟩

theorem audit_writer {X : Type} {s : X → List Bool} {n : X → Nat} (hn : Counts s n)
    (a : ∀ x, P.RowsAt (bound K (n x))) (ha : Writes s (fun x => List.ofFn (a x)))
    (u : ∀ x, Transcript (challenge K P (n x))) (hu : Writes s (fun x => List.ofFn (u x)))
    (z : ∀ x, Transcript (response K P (n x))) (hz : Writes s (fun x => List.ofFn (z x))) :
    Tests s (fun x => audit K P (n x) (a x) (u x) (z x)) := by
  have hm := (sizes K P hn).1
  have hp := hm.eval P.proofSize
  have one := Counts.constant s 1
  let l := fun x => fgmProof (K.coins.eval (n x)) (sizeAt K P (n x) (bound K (n x)))
  obtain ⟨hf, hg⟩ := Writes.blocks (n := fun x => n x + 1 + tapeSize K (n x))
    ((hm.add one).add (hp.add hp)) hu
  obtain ⟨hi, hr⟩ := Writes.blocks (n := fun x => tapeSize K (n x)) (hn.add one) hg
  obtain ⟨hb, he⟩ := Writes.blocks (n := fun x => P.proofSize.eval (bound K (n x)) + l x) one hz
  obtain ⟨hy, hv⟩ := Writes.blocks (n := l) hp he
  let q := fun x => PaddedBatch.Decode.address (n x) (readPair (readPair (u x)).2).1
  have hw : Writes s (fun x => (q x).val) := UniformCheck.address_writer hn _ hi
  have hbit := Tests.digit hb (fun _ => 0) (Counts.constant _ 0)
  have ht := hw.length.eval K.time
  obtain ⟨hc, hk⟩ := fgm_counts (hw.length.eval K.coins) (ht.add (ht.mul hp))
  have hcoin := prefix_writer hc (fun x => coins_le K (q x).property) _ hr
  have hpr := prefix_writer hk (fun x => proof_le K P (m := bound K (n x)) (q x).property) _ hv
  exact (UniformCheck.challenge_writer P hm a ha _ hf).and
    ((P.check_writer hm a ha hw hbit _ hy).and
      (amplified_writer K P hm false hw hbit a ha _ hcoin _ hpr))

private theorem padded {L : List Bool → Prop} {p q r : Nat → Nat}
    (hp : Counts (id : List Bool → List Bool) (fun w => p w.length))
    (hq : Counts (id : List Bool → List Bool) (fun w => q w.length))
    (hr : Counts (id : List Bool → List Bool) (fun w => r w.length))
    (test : (w : List Bool) → Transcript (p w.length) → Transcript (q w.length) →
      Transcript (r w.length) → Bool)
    (ht : ∀ {A : Type} {s : A → List Bool} (w : A → List Bool)
      (x : ∀ a, Transcript (p (w a).length)) (y : ∀ a, Transcript (q (w a).length))
      (z : ∀ a, Transcript (r (w a).length)),
      Writes s w → Writes s (fun a => List.ofFn (x a)) → Writes s (fun a => List.ofFn (y a)) →
      Writes s (fun a => List.ofFn (z a)) → Tests s (fun a => test (w a) (x a) (y a) (z a)))
    (h : ∀ w, L w ↔ ∃ x, ∀ y, ∃ z, test w x y z = true) : InSigmaThree L := by
  obtain ⟨p', ep⟩ := unary_bound hp
  obtain ⟨q', eq⟩ := unary_bound hq
  obtain ⟨r', er⟩ := unary_bound hr
  refine SemanticGraph.sigmaThree_of_tests p' q' r' (fun w x y z =>
    test w (padCoinPrefix (ep w.length) x) (padCoinPrefix (eq w.length) y)
      (padCoinPrefix (er w.length) z)) ?_ ?_
  · let D := Σ w : List Bool, Transcript (p'.eval w.length) ×
      Transcript (q'.eval w.length) × Transcript (r'.eval w.length)
    let src (d : D) := SemanticGraph.PackFourTM.packed d.1 (List.ofFn d.2.1)
      (List.ofFn d.2.2.1) (List.ofFn d.2.2.2)
    obtain ⟨hw, hxyz⟩ := read_frame (w := fun d : D => d.1)
      (r := fun d => frame (List.ofFn d.2.1) (frame (List.ofFn d.2.2.1) (List.ofFn d.2.2.2)))
      ((Writes.input src).eq fun d => by simp only [src, SemanticGraph.PackFourTM.packed, frame, List.append_assoc])
    obtain ⟨hx, hyz⟩ := read_frame (w := fun d : D => List.ofFn d.2.1)
      (r := fun d => frame (List.ofFn d.2.2.1) (List.ofFn d.2.2.2)) hxyz
    obtain ⟨hy, hz⟩ := read_frame (w := fun d : D => List.ofFn d.2.2.1)
      (r := fun d => List.ofFn d.2.2.2) hyz
    exact ht Sigma.fst _ _ _ hw
      (prefix_writer (hp.pull Sigma.fst hw) (fun d => ep d.1.length) (fun d => d.2.1) hx)
      (prefix_writer (hq.pull Sigma.fst hw) (fun d => eq d.1.length) (fun d => d.2.2.1) hy)
      (prefix_writer (hr.pull Sigma.fst hw) (fun d => er d.1.length) (fun d => d.2.2.2) hz)
  · intro w
    rw [h]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨x', rfl⟩ := prefix_onto (ep w.length) x
      refine ⟨x', fun v => ?_⟩
      obtain ⟨z, hz⟩ := hx (padCoinPrefix (eq w.length) v)
      obtain ⟨z', rfl⟩ := prefix_onto (er w.length) z
      exact ⟨z', hz⟩
    · rintro ⟨x, hx⟩
      refine ⟨padCoinPrefix (ep w.length) x, fun v => ?_⟩
      obtain ⟨v', rfl⟩ := prefix_onto (eq w.length) v
      obtain ⟨z, hz⟩ := hx v'
      exact ⟨_, hz⟩


end
end CertifiedCheck

open CertifiedCheck

/-- With unrestricted two-sided advice, the only third-block witnesses are
answers to the advice audit. They are independent of the simulated run. -/
theorem checkable_advice_sigma_three {O L : List Bool → Prop}
    (hchk : UniformCheckable O) (hadv : TwoSidedAdvice O)
    (hl : InSigmaTwoOracle O L) : InSigmaThree L := by
  obtain ⟨K⟩ := checker_exists hchk
  obtain ⟨P, ok⟩ := AdviceTable.obtain_table hadv
  obtain ⟨M, p, q, time, hL⟩ := hl
  let uLen : Polynomial Nat := 2 * X + 1 + p
  let inLen : Polynomial Nat := 2 * uLen + 1 + q
  let addr : Polynomial Nat := inLen + time * C (BitOracleRepeat.growth M)
  let first (n : Nat) := p.eval n + P.length (bound K (addr.eval n))
  let second (n : Nat) := q.eval n + (time.eval n + time.eval n * P.proofSize.eval (bound K (addr.eval n)))
  let runTest (w : List Bool) (u : Transcript (first w.length)) (v : Transcript (second w.length)) : Bool :=
    let n := w.length
    let m := bound K (addr.eval n)
    let T := time.eval n
    let left := readPair (m := p.eval n) (n := P.length m) u
    let right := readPair (m := q.eval n) (n := T + T * P.proofSize.eval m) v
    let tail := readPair (m := T) (n := T * P.proofSize.eval m) right.2
    let inp := beforeInput (beforeInput w left.1) right.1
    !(traceCertified M P m left.2 T inp tail.1 tail.2) ||
      report M (replay M inp (List.ofFn tail.1))
  let test (w : List Bool) (u : Transcript (first w.length))
      (v : Transcript (second w.length + challenge K P (addr.eval w.length)))
      (z : Transcript (response K P (addr.eval w.length))) : Bool :=
    let i := addr.eval w.length
    let sp := readPair (m := second w.length) (n := challenge K P i) v
    let a := (readPair (m := p.eval w.length) (n := P.length (bound K i)) u).2
    audit K P i a sp.2 z && runTest w u sp.1
  have idn := (Writes.input (id : List Bool → List Bool)).length
  obtain ⟨hm0, hch0, hres0⟩ := sizes K P (idn.eval addr)
  have hfirst : Counts (id : List Bool → List Bool) (fun w => first w.length) :=
    (idn.eval p).add ((hm0.add (Counts.constant _ 1)).mul (hm0.eval P.advice))
  have hsecond : Counts (id : List Bool → List Bool) (fun w => second w.length) :=
    (idn.eval q).add ((idn.eval time).add ((idn.eval time).mul (hm0.eval P.proofSize)))
  refine CertifiedCheck.padded (p := first)
    (q := fun n => second n + challenge K P (addr.eval n)) (r := fun n => response K P (addr.eval n))
    hfirst (hsecond.add hch0) hres0 test ?_ ?_
  · intro X s w u v z hw hu hv hz
    have hm := (sizes K P (hw.length.eval addr)).1
    obtain ⟨hv', hch⟩ := Writes.blocks (n := fun x => challenge K P (addr.eval (w x).length))
      (hsecond.pull w hw) hv
    have hT := hw.length.eval time
    have hp := hw.length.eval p
    have hq := hw.length.eval q
    have hps := hm.eval P.proofSize
    obtain ⟨hx, ha⟩ := Writes.blocks (n := fun z => P.length (bound K (addr.eval (w z).length))) hp hu
    obtain ⟨hy, hrest⟩ := Writes.blocks
      (n := fun z => time.eval (w z).length + time.eval (w z).length * P.proofSize.eval (bound K (addr.eval (w z).length)))
      hq hv'
    obtain ⟨hans, hprf⟩ := Writes.blocks
      (n := fun z => time.eval (w z).length * P.proofSize.eval (bound K (addr.eval (w z).length)))
      hT hrest
    have hin : Writes s (fun z => beforeInput (beforeInput (w z) (readPair (u z)).1) (readPair (readPair (v z)).1).1) :=
      (hw.pair hx).pair hy
    have hc := traceCertified_writer M P hm _ ha hT hin _ hans _ hprf
    have hrep := (Batch.result_writer M hin hans true).eq fun _ => rfl
    exact (audit_writer K P (hw.length.eval addr) _ ha _ hch _ hz).and (hc.not.or hrep)
  · intro w
    rw [(hL w).2]
    let n := w.length
    let m := bound K (addr.eval n)
    let T := time.eval n
    have in_len (x : Transcript (p.eval n)) (y : Transcript (q.eval n)) :
        (beforeInput (beforeInput w x) y).length = inLen.eval n := by
      simp only [inLen, uLen, beforeInput, frame, List.length_append, ThresholdEncoding.unary_length,
        List.length_ofFn, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, n]
      omega
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha⟩ := AdviceTable.exists_exact ok m
      obtain ⟨u, hu⟩ := pair_onto_bits (p.eval n) (P.length m) (x, a)
      refine ⟨u, fun v => ?_⟩
      let sp := readPair (m := second n) (n := challenge K P (addr.eval n)) v
      obtain ⟨z, hz⟩ := audit_complete K P (n := addr.eval n) ha sp.2
      refine ⟨z, ?_⟩
      simp only [test, runTest, hu, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨hz, ?_⟩
      by_cases hc : traceCertified M P m a T (beforeInput (beforeInput w x) (readPair sp.1).1)
          (readPair (readPair sp.1).2).1 (readPair (readPair sp.1).2).2 = true
      · right
        exact traceCertified_report (hx (readPair sp.1).1)
          (fun z b ev hev => by
            have fit : z.length ≤ m := by
              by_contra hlt; simp [AdviceTable.check, hlt] at hev
            exact (ha z fit b).mp ⟨ev, hev⟩) hc
      · exact Or.inl (Bool.eq_false_iff.mpr hc)
    · rintro ⟨u, hu⟩
      let x := (readPair (m := p.eval n) (n := P.length m) u).1
      let a := (readPair (m := p.eval n) (n := P.length m) u).2
      have split (v : Transcript (second n)) (ch : Transcript (challenge K P (addr.eval n))) :
          (∃ z, audit K P (addr.eval n) a ch z = true) ∧ runTest w u v = true := by
        obtain ⟨vv, hvv⟩ := pair_onto_bits _ _ (v, ch)
        obtain ⟨z, hz⟩ := hu vv
        simp only [test, hvv, Bool.and_eq_true] at hz
        exact ⟨⟨z, hz.1⟩, hz.2⟩
      have loc := audit_exact K P (n := addr.eval n) (a := a)
        (fun ch => (split (fun _ => false) ch).1)
      refine ⟨x, fun y => ?_⟩
      obtain ⟨b, hb⟩ := (hL w).1 x y
      obtain ⟨d, ran, stop, out⟩ := hb
      obtain ⟨qs, k, hk, tr⟩ := TraceWithin.of_run M.queryAt ran
      have cov : ∀ z ∈ qs, ∃ ev, P.check m a z (characteristic O z) ev = true := by
        intro z hz
        apply (loc z ?_ _).mpr rfl
        have hlen := query_len_le_of_trace tr hz
        rw [in_len] at hlen
        have hmul : k * BitOracleRepeat.growth M ≤ time.eval n * BitOracleRepeat.growth M :=
          Nat.mul_le_mul_right (BitOracleRepeat.growth M) hk
        have haddr : addr.eval n = inLen.eval n + time.eval n * BitOracleRepeat.growth M := by
          simp only [addr, eval_add, eval_mul, eval_C]
        rw [haddr]
        exact hlen.trans (Nat.add_le_add_left hmul _)
      obtain ⟨ans, prf, hcert, hrep⟩ := traceCertified_honest tr hk stop cov
      obtain ⟨tail, htail⟩ := pair_onto_bits T (T * P.proofSize.eval m) (ans, prf)
      obtain ⟨v, hv⟩ := pair_onto_bits (q.eval n) (T + T * P.proofSize.eval m) (y, tail)
      have hv' := (split v (fun _ => false)).2
      dsimp only [runTest] at hv'
      rw [hv, htail] at hv'
      change (!traceCertified M P m a T (beforeInput (beforeInput w x) y) ans prf ||
        report M (replay M (beforeInput (beforeInput w x) y) (List.ofFn ans))) = true at hv'
      rw [hcert, Bool.not_true, Bool.false_or] at hv'
      rw [hrep, report, out] at hv'
      change b = true at hv'
      subst hv'
      exact returns_of_trace tr hk stop |> fun hr => by rwa [out] at hr

end NPOracle.H2Lowness
