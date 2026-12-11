import Theoretical.Semantic.SemanticGraphE5Model
import Theoretical.Semantic.SemanticGraphE1
import Theoretical.Semantic.Completion
import Theoretical.Rank.RankProgramNP
import Paper.Alternation

/-! E4–E5: Uniform polynomial-time NP verifier for the minimal monotone completion
`Completion G F` (and `RankTruncation.Uniform` lifting), `Π₂ᴾ`-completeness of
certificate-preserving validity `RelValid`, and the 4-query witness showing that
minimum RV graphs need not be unique and their intersection need not be RV. -/

namespace NPOracle.SemanticGraph

open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit AdaptiveSATBlocks TodaExistential.Timed CertificateVerifier

/-! ### 1. E4: Uniform NP verifier for `CompletionLang` and `RankTruncation.Program` -/

theorem certifiedBefore_witness_iff (F : RawSystem) (i : Fin F.q) (p : History i) :
    (∃ x : Transcript F.q, CertifiedBefore F.system x i.val ∧ history x i = p) ↔
    ∃ α : Transcript (F.q * F.witnessBits),
      ∀ j : Fin i.val, p j = true →
        (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
          (Fin.append (fun k : Fin j.val => p ⟨k.val, k.isLt.trans j.isLt⟩)
            (readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true := by
  constructor
  · rintro ⟨x, hx, hxp⟩
    have hex : ∀ j : Fin F.q, ∃ w : Transcript F.witnessBits,
        j.val < i.val → x j = true → (F.verify j).eval (Fin.append (history x j) w) = true := by
      intro j
      by_cases hj : j.val < i.val ∧ x j = true
      · obtain ⟨w, hw⟩ := hx j hj.1 hj.2
        exact ⟨w, fun _ _ => hw⟩
      · exact ⟨fun _ => false, fun h1 h2 => (hj ⟨h1, h2⟩).elim⟩
    choose wf hwf using hex
    refine ⟨fun s => wf (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2, fun j hpj => ?_⟩
    have hxj : x ⟨j.val, j.isLt.trans i.isLt⟩ = true := by
      simpa [← hxp, history] using hpj
    have hrt : readTable (fun s => wf (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)
        ⟨j.val, j.isLt.trans i.isLt⟩ = wf ⟨j.val, j.isLt.trans i.isLt⟩ := by
      funext b; dsimp [AdaptiveSATBlocks.readTable]; rw [Equiv.symm_apply_apply]
    rw [hrt]
    convert hwf ⟨j.val, j.isLt.trans i.isLt⟩ j.isLt hxj using 2
    funext s; rw [← hxp]; rfl
  · rintro ⟨α, hα⟩
    refine ⟨fun j => if hj : j.val < i.val then p ⟨j.val, hj⟩ else false, fun j hj hxj => ?_, ?_⟩
    · simp only [hj, ↓reduceDIte] at hxj
      refine ⟨readTable α j, ?_⟩
      convert hα ⟨j.val, hj⟩ hxj using 2
      funext s; by_cases hs : s.val < j.val
      · simp [Fin.append, Fin.addCases, hs, history, show s.val < i.val by omega]
      · simp [Fin.append, Fin.addCases, hs]
    · funext j; simp [history, j.isLt]

theorem completion_witness_iff (F : RawSystem) (G : SignedDAG F.q) (i : Fin F.q) (q' : History i) :
    Completion G F.system i q' ↔
    ∃ (p : History i) (α : Transcript (F.q * F.witnessBits)) (w : Transcript F.witnessBits),
      (∀ j : Fin i.val, p j = true →
        (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
          (Fin.append (fun k : Fin j.val => p ⟨k.val, k.isLt.trans j.isLt⟩)
            (readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true) ∧
      LocalLE G i p q' ∧
      (F.verify i).eval (Fin.append p w) = true := by
  constructor
  · rintro ⟨x, hx, ⟨w, hw⟩, hle⟩
    obtain ⟨α, hα⟩ := (certifiedBefore_witness_iff F i (history x i)).mp ⟨x, hx, rfl⟩
    exact ⟨history x i, α, w, hα, hle, hw⟩
  · rintro ⟨p, α, w, hα, hle, hw⟩
    obtain ⟨x, hx, rfl⟩ := (certifiedBefore_witness_iff F i p).mpr ⟨α, hα⟩
    exact ⟨x, hx, ⟨w, hw⟩, hle⟩

theorem isValidCompletionQuery_tests {A : Type} {s code : A → List Bool} (hc : Writes s code) :
    Tests s (fun a => (decodeCompletionQuery (code a)).isSome) := by
  let len := fun a => (indexOnes.apply false (code a)).length
  let r0 := fun a => (code a).drop (len a + 1)
  let fg := fun a => (r0 a).take (len a)
  let rest := fun a => (r0 a).drop (len a)
  let flen := fun a => (indexOnes.apply false (fg a)).length
  let fBits := fun a => ((fg a).drop (flen a + 1)).take (flen a)
  let q := fun a => (indexOnes.apply false (fBits a)).length
  let iv := fun a => (indexOnes.apply false (rest a)).length
  let pBits := fun a => (rest a).drop (iv a + 1)
  have hu0 := hasUnary_tests hc
  have hlen : Counts s len := hc.ones
  have hr0 : Writes s r0 := hc.drop (hlen.add (Counts.constant s 1))
  have hfit := hlen.le hr0.length
  have hfg : Writes s fg := hr0.take hlen
  have hrest : Writes s rest := hr0.drop hlen
  have hfgOk := isValidGraphInstance_tests hfg
  have hflen : Counts s flen := hfg.ones
  have hfBits : Writes s fBits := (hfg.drop (hflen.add (Counts.constant s 1))).take hflen
  have hq : Counts s q := hfBits.ones
  have hu1 := hasUnary_tests hrest
  have hiv : Counts s iv := hrest.ones
  have hpBits : Writes s pBits := hrest.drop (hiv.add (Counts.constant s 1))
  refine (hu0.and (hfit.and (hfgOk.and (hu1.and ((hiv.lt hq).and (hpBits.length.equal hiv)))))).same fun a =>
    Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, decodeCompletionQuery, bind]
  cases hr : readUnary (code a) with
  | none => simp
  | some p0 =>
    obtain ⟨l, r0v⟩ := p0
    obtain ⟨hl, hr0e⟩ := readUnary_some_vals hr
    have hfg' : fg a = r0v.take l := by dsimp [fg, r0, len]; rw [hl, hr0e]
    have hrst' : rest a = r0v.drop l := by dsimp [rest, r0, len]; rw [hl, hr0e]
    simp only [Option.isSome_some, true_and, Option.bind_some, show len a = l from hl,
      show r0 a = r0v by dsimp [r0, len]; rw [hl, hr0e]]
    split_ifs with hle
    · simp only [hle, true_and, hfg']
      cases hG : decodeGraphInstance (r0v.take l) with
      | none => simp
      | some inst =>
        obtain ⟨F, G⟩ := inst
        obtain ⟨gBits, hgb, _, _⟩ := decodeGraphInstance_spec hG
        have hq' : q a = F.q := by
          dsimp [q, fBits, flen]
          rw [hfg', hgb, frame, List.append_assoc, first_ones, List.length_replicate,
            List.drop_left' (unary_length _), List.take_left, RawSystem.encode,
            List.append_assoc, first_ones, List.length_replicate]
        simp only [Option.isSome_some, true_and, Option.bind_some, hq', hrst']
        cases hu : readUnary (r0v.drop l) with
        | none => simp
        | some p1 =>
          obtain ⟨i, pb⟩ := p1
          obtain ⟨hi, hpe⟩ := readUnary_some_vals hu
          have hi' : iv a = i := by dsimp [iv]; rw [hrst', hi]
          have hp' : pBits a = pb := by dsimp [pBits]; rw [hrst', hi', hpe]
          simp only [Option.isSome_some, true_and, Option.bind_some, hi', hp']
          by_cases h1 : i < F.q <;> by_cases h2 : pb.length = i <;> simp [h1, h2]
    · simp [hle]

theorem decodeCompletionQuery_spec {bits : List Bool} {F : RawSystem} {G : Signs F.q}
    {i : Fin F.q} {p : History i} (h : decodeCompletionQuery bits = some ⟨F, G, i, p⟩) :
    ∃ gBits : List Bool,
      bits = frame (frame F.encode gBits) (unary i.val ++ List.ofFn p) ∧
      gBits.length = 2 * (F.q * F.q) ∧
      G = ThresholdEncoding.readSigns F.q gBits ∧
      F.q ≤ bits.length ∧ F.witnessBits ≤ bits.length := by
  unfold decodeCompletionQuery at h
  simp only [bind] at h
  cases hu0 : readUnary bits with
  | none => rw [hu0] at h; cases h
  | some p0 =>
    obtain ⟨l, r0⟩ := p0
    rw [hu0, Option.bind_some] at h
    split_ifs at h with hle
    · cases hG : decodeGraphInstance (r0.take l) with
      | none => rw [hG] at h; cases h
      | some inst =>
        obtain ⟨F', G'⟩ := inst
        rw [hG, Option.bind_some] at h
        cases hu1 : readUnary (r0.drop l) with
        | none => rw [hu1] at h; cases h
        | some p1 =>
          obtain ⟨iv, pb⟩ := p1
          rw [hu1, Option.bind_some] at h
          split_ifs at h with h1 h2
          · simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
            obtain ⟨rfl, hrest⟩ := h
            obtain ⟨rfl, hrest2⟩ := Sigma.mk.inj (eq_of_heq hrest)
            obtain ⟨rfl, hpEq⟩ := Sigma.mk.inj (eq_of_heq hrest2)
            obtain rfl := eq_of_heq hpEq
            obtain ⟨gBits, hfg, hgl, hGe⟩ := decodeGraphInstance_spec hG
            have hlEq : l = (frame F'.encode gBits).length := by
              rw [← hfg, List.length_take, min_eq_left hle]
            have hpbEq : pb = List.ofFn (fun j : Fin iv => pb.get (j.cast h2.symm)) := by
              apply List.ext_getElem <;> simp [h2]
            have hbits : bits = frame (frame F'.encode gBits)
                (unary iv ++ List.ofFn (fun j : Fin iv => pb.get (j.cast h2.symm))) := by
              rw [readUnary_prefix hu0, show r0 = r0.take l ++ r0.drop l from (List.take_append_drop l r0).symm,
                hfg, readUnary_prefix hu1, ← hpbEq, hlEq]; simp [frame, List.append_assoc]
            have hfl : F'.encode.length ≤ bits.length := by
              rw [hbits, frame, frame]; simp; omega
            exact ⟨gBits, hbits, hgl, hGe, (rawSystem_q_le_len F').trans hfl, (rawSystem_w_le_len F').trans hfl⟩

/-- E4: The uniform minimal monotone completion language `CompletionLang` is in `NP`. -/
theorem completionLang_in_np : InNP CompletionLang := by
  let pw : Polynomial Nat := X + (X * X + X)
  let test (bits : List Bool) (u : Transcript (pw.eval bits.length)) : Bool :=
    match hdec : decodeCompletionQuery bits with
    | none => false
    | some ⟨F, G, i, q'⟩ =>
      have hsp := decodeCompletionQuery_spec hdec
      have hq : F.q ≤ bits.length := hsp.choose_spec.2.2.2.1
      have hw : F.witnessBits ≤ bits.length := hsp.choose_spec.2.2.2.2
      have hpw : pw.eval bits.length = bits.length + (bits.length * bits.length + bits.length) := by simp [pw]
      let p : History i := fun k => u ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩
      let α : Transcript (F.q * F.witnessBits) := fun k =>
        u ⟨bits.length + k.val, by
          have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩
      let w : Transcript F.witnessBits := fun k =>
        u ⟨bits.length + bits.length * bits.length + k.val, by have := k.isLt; omega⟩
      @decide (∀ j : Fin i.val, p j = true →
        (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
          (Fin.append (fun k : Fin j.val => p ⟨k.val, k.isLt.trans j.isLt⟩)
            (AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true)
        (Classical.propDecidable _) &&
      @decide (LocalLE G.graph i p q') (Classical.propDecidable _) &&
      (F.verify i).eval (Fin.append p w)
  have htest_none : ∀ {bits u}, decodeCompletionQuery bits = none → test bits u = false := by
    intro bits u hn; dsimp only [test]; split
    · rfl
    · rename_i _ h'; rw [hn] at h'; cases h'
  have htest_some : ∀ {bits u F G i q'} (hd : decodeCompletionQuery bits = some ⟨F, G, i, q'⟩),
      test bits u =
        (let hsp := decodeCompletionQuery_spec hd
         let hq := hsp.choose_spec.2.2.2.1
         let hw := hsp.choose_spec.2.2.2.2
         let p : History i := fun k => u ⟨k.val, by have := k.isLt; have := i.isLt; simp [pw]; omega⟩
         let α : Transcript (F.q * F.witnessBits) := fun k =>
           u ⟨bits.length + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; simp [pw]; omega⟩
         let w : Transcript F.witnessBits := fun k =>
           u ⟨bits.length + bits.length * bits.length + k.val, by have := k.isLt; simp [pw]; omega⟩
         @decide (∀ j : Fin i.val, p j = true →
           (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
             (Fin.append (fun k : Fin j.val => p ⟨k.val, k.isLt.trans j.isLt⟩)
               (AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true)
           (Classical.propDecidable _) &&
         @decide (LocalLE G.graph i p q') (Classical.propDecidable _) &&
         (F.verify i).eval (Fin.append p w)) := by
    intro bits u F G i q' hd; dsimp only [test]; split
    · rename_i h'; rw [hd] at h'; cases h'
    · rename_i F' G' i' q'' h'; rw [hd] at h'; cases Option.some.inj h'; rfl
  have ht : Tests (fun a : (Σ bits : List Bool, Transcript (pw.eval bits.length)) => beforeInput a.1 a.2)
      (fun a => test a.1 a.2) := by
    let D := Σ bits : List Bool, Transcript (pw.eval bits.length)
    let src := fun a : D => beforeInput a.1 a.2
    obtain ⟨hb, hu⟩ := read_frame (s := src) (w := fun a => a.1) (r := fun a => List.ofFn a.2) (Writes.input src)
    let good (a : D) := (decodeCompletionQuery a.1).isSome = true
    refine Writes.decideCases (p := good) ((isValidCompletionQuery_tests hb).same fun a => by simp [good]) ?_
      ((Tests.fixed _ false).same fun a =>
        (htest_none (Option.not_isSome_iff_eq_none.mp (by simpa [good] using a.2))).symm)
    have hsb : Writes (fun a : Subtype good => src a.1) (fun a => a.1.1) := hb.reindex Subtype.val
    have hsu : Writes (fun a : Subtype good => src a.1) (fun a => List.ofFn a.1.2) := hu.reindex Subtype.val
    let entry (a : Subtype good) := (decodeCompletionQuery a.1.1).get a.2
    have hget0 (a : Subtype good) : decodeCompletionQuery a.1.1 = some (entry a) := (Option.some_get a.2).symm
    let gBitsOf (a : Subtype good) := Classical.choose (decodeCompletionQuery_spec (hget0 a))
    have hgSpec (a : Subtype good) := Classical.choose_spec (decodeCompletionQuery_spec (hget0 a))
    have hfr : Writes _ (fun a : Subtype good =>
        frame (frame (entry a).1.encode (gBitsOf a)) (unary (entry a).2.2.1.val ++ List.ofFn (entry a).2.2.2)) :=
      hsb.eq fun a => (hgSpec a).1
    obtain ⟨hfg, hip⟩ := read_frame hfr
    obtain ⟨hF, hgW⟩ := read_frame hfg
    obtain ⟨hi, hq'W⟩ := Writes.splitUnary (n := fun a => (entry a).2.2.1.val) hip
    obtain ⟨hq, hwb, _⟩ := rawSystem_params_writes hF
    have hqLe (a : Subtype good) : (entry a).1.q ≤ a.1.1.length := (hgSpec a).2.2.2.1
    have hwLe (a : Subtype good) : (entry a).1.witnessBits ≤ a.1.1.length := (hgSpec a).2.2.2.2
    let pOf (a : Subtype good) : History (entry a).2.2.1 := fun k =>
      a.1.2 ⟨k.val, by have := hqLe a; have := k.isLt; have := (entry a).2.2.1.isLt; simp [pw]; omega⟩
    let αOf (a : Subtype good) : Transcript ((entry a).1.q * (entry a).1.witnessBits) := fun k =>
      a.1.2 ⟨a.1.1.length + k.val, by
        have := Nat.mul_le_mul (hqLe a) (hwLe a); have := k.isLt; simp [pw]; omega⟩
    let wOf (a : Subtype good) : Transcript (entry a).1.witnessBits := fun k =>
      a.1.2 ⟨a.1.1.length + a.1.1.length * a.1.1.length + k.val, by
        have := hwLe a; have := k.isLt; simp [pw]; omega⟩
    have hpW : Writes _ (fun a => List.ofFn (pOf a)) := (hsu.take hi).eq fun a => by
      apply List.ext_getElem
      · simp [pw]; have := hqLe a; have := (entry a).2.2.1.isLt; omega
      · intro k _ _; simp [pOf]
    have hαW : Writes _ (fun a => List.ofFn (αOf a)) := ((hsu.drop hsb.length).take (hq.mul hwb)).eq fun a => by
      apply List.ext_getElem
      · simp [pw]; have := Nat.mul_le_mul (hqLe a) (hwLe a); omega
      · intro k _ _; simp [αOf]
    have hwW : Writes _ (fun a => List.ofFn (wOf a)) :=
      ((hsu.drop (hsb.length.add (hsb.length.mul hsb.length))).take hwb).eq fun a => by
        apply List.ext_getElem
        · simp [pw]; have := hwLe a; omega
        · intro k _ _; simp [wOf]
    have hcert := prefixCertified_checks hF (fun a => (entry a).2.2.1) hi pOf hpW αOf hαW
    have hle := localLE_raw_checks hq hgW (fun a => (entry a).2.2.1) hi pOf (fun a => (entry a).2.2.2) hpW hq'W
    have hev := evalRawVerify_tests hF (fun a => (entry a).2.2.1) hi pOf hpW wOf hwW
    refine ((hcert.and hle).and hev.isTrue).same fun a => Bool.eq_iff_iff.mpr ?_
    have hGe : (entry a).2.1 = ThresholdEncoding.readSigns (entry a).1.q (gBitsOf a) := (hgSpec a).2.2.1
    dsimp only
    rw [htest_some (u := a.1.2) (hget0 a)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, pOf, αOf, wOf]
    rw [← hGe]; rfl
  have hnp := UniformTwo.np_of_tests pw test ht
  convert hnp using 1
  funext bits; apply propext
  cases hdec : decodeCompletionQuery bits with
  | none => simp [CompletionLang, hdec, htest_none hdec]
  | some inst =>
    obtain ⟨F, G, i, q'⟩ := inst
    have hsp := decodeCompletionQuery_spec hdec
    obtain ⟨_, _, _, _, hq, hw⟩ := hsp
    have hpw : pw.eval bits.length = bits.length + (bits.length * bits.length + bits.length) := by simp [pw]
    simp only [CompletionLang, hdec, Option.some.injEq, exists_eq_left', completion_witness_iff]
    constructor
    · rintro ⟨p, α, w, h1, h2, h3⟩
      let u : Transcript (pw.eval bits.length) := fun s =>
        if hs1 : s.val < i.val then p ⟨s.val, hs1⟩
        else if hs2 : bits.length ≤ s.val ∧ s.val - bits.length < F.q * F.witnessBits then α ⟨s.val - bits.length, hs2.2⟩
        else if hs3 : bits.length + bits.length * bits.length ≤ s.val ∧
            s.val - (bits.length + bits.length * bits.length) < F.witnessBits then
          w ⟨s.val - (bits.length + bits.length * bits.length), hs3.2⟩
        else false
      refine ⟨u, ?_⟩
      have hpE : (fun k : Fin i.val => u ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩) = p :=
        funext fun k => by simp [u, k.isLt]
      have hαE : (fun k : Fin (F.q * F.witnessBits) => u ⟨bits.length + k.val, by
          have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩) = α :=
        funext fun k => by simp [u, show ¬ bits.length + k.val < i.val by have := i.isLt; omega, k.isLt]
      have hwE : (fun k : Fin F.witnessBits => u ⟨bits.length + bits.length * bits.length + k.val, by
          have := k.isLt; omega⟩) = w :=
        funext fun k => by
          have h1' : ¬ bits.length + bits.length * bits.length + k.val < i.val := by have := i.isLt; omega
          have h2' : ¬ (bits.length ≤ bits.length + bits.length * bits.length + k.val ∧
              bits.length + bits.length * bits.length + k.val - bits.length < F.q * F.witnessBits) := by
            have := Nat.mul_le_mul hq hw; omega
          simp [u, h1', h2', k.isLt]
      have ht := htest_some (u := u) hdec; rw [ht]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hgoal : ∀ (p' : History i) (α' : Transcript (F.q * F.witnessBits)) (w' : Transcript F.witnessBits),
          p' = p → α' = α → w' = w →
          ((∀ j : Fin i.val, p' j = true →
            (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
              (Fin.append (fun k : Fin j.val => p' ⟨k.val, k.isLt.trans j.isLt⟩)
                (AdaptiveSATBlocks.readTable α' ⟨j.val, j.isLt.trans i.isLt⟩)) = true) ∧
           LocalLE G.graph i p' q') ∧
          (F.verify i).eval (Fin.append p' w') = true := by
        rintro _ _ _ rfl rfl rfl; exact ⟨⟨h1, h2⟩, h3⟩
      exact hgoal _ _ _ hpE hαE hwE
    · rintro ⟨u, hu⟩
      have ht := htest_some (u := u) hdec; rw [ht] at hu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
      exact ⟨_, _, _, hu.1.1, hu.1.2, hu.2⟩

theorem completionProgram_system (F : RawSystem) (G : Signs F.q) :
    (completionProgram F G).system = Completion G.graph F.system := by
  funext i q'; apply propext
  rw [RankTruncation.Program.system]
  rw [completion_witness_iff F G.graph i q']
  constructor
  · rintro ⟨u, hu⟩
    simp only [completionProgram, Bool.and_eq_true, decide_eq_true_eq] at hu
    exact ⟨_, _, _, hu.1.1, hu.1.2, hu.2⟩
  · rintro ⟨p, α, w, h1, h2, h3⟩
    let u : Transcript (F.q + (F.q * F.witnessBits + F.witnessBits)) := fun s =>
      if hs1 : s.val < i.val then p ⟨s.val, hs1⟩
      else if hs2 : F.q ≤ s.val ∧ s.val - F.q < F.q * F.witnessBits then α ⟨s.val - F.q, hs2.2⟩
      else if hs3 : F.q + F.q * F.witnessBits ≤ s.val ∧
          s.val - (F.q + F.q * F.witnessBits) < F.witnessBits then
        w ⟨s.val - (F.q + F.q * F.witnessBits), hs3.2⟩
      else false
    refine ⟨u, ?_⟩
    have hiLt : i.val < F.q := i.isLt
    have hpE : (fun k : Fin i.val => u ⟨k.val, by have := k.isLt; omega⟩) = p :=
      funext fun k => by simp [u, k.isLt]
    have hαE : (fun k : Fin (F.q * F.witnessBits) => u ⟨F.q + k.val, by have := k.isLt; omega⟩) = α :=
      funext fun k => by simp [u, show ¬ F.q + k.val < i.val by omega, k.isLt]
    have hwE : (fun k : Fin F.witnessBits => u ⟨F.q + F.q * F.witnessBits + k.val, by have := k.isLt; omega⟩) = w :=
      funext fun k => by
        simp [u, show ¬ F.q + F.q * F.witnessBits + k.val < i.val by omega,
          show ¬ (F.q ≤ F.q + F.q * F.witnessBits + k.val ∧
            F.q + F.q * F.witnessBits + k.val - F.q < F.q * F.witnessBits) by omega, k.isLt]
    simp only [completionProgram, Bool.and_eq_true, decide_eq_true_eq]
    have hgoal : ∀ (p' : History i) (α' : Transcript (F.q * F.witnessBits)) (w' : Transcript F.witnessBits),
        p' = p → α' = α → w' = w →
        ((∀ j : Fin i.val, p' j = true →
          (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
            (Fin.append (fun k : Fin j.val => p' ⟨k.val, k.isLt.trans j.isLt⟩)
              (AdaptiveSATBlocks.readTable α' ⟨j.val, j.isLt.trans i.isLt⟩)) = true) ∧
         LocalLE G.graph i p' q') ∧
        (F.verify i).eval (Fin.append p' w') = true := by
      rintro _ _ _ rfl rfl rfl; exact ⟨⟨h1, h2⟩, h3⟩
    exact hgoal _ _ _ hpE hαE hwE

/-- E4 (uniformity + rank invariance): the family `completionProgram F G` is
`RankTruncation.Uniform` over encoded pairs `(F, G)`, and when `RelativeValid G F`
it is `Valid`, shares the exact same certificates as `F`, and every RV-valid
certificate-equivalent completion has the same actual alternation rank. -/
theorem completionProgram_uniform :
    RankTruncation.Uniform (fun a : (Σ F : RawSystem, Signs F.q) => encodeGraphInstance a.1 a.2)
      (fun a => completionProgram a.1 a.2) := by
  let src := fun a : (Σ F : RawSystem, Signs F.q) => encodeGraphInstance a.1 a.2
  obtain ⟨hF0, _⟩ := read_frame (s := src) (w := fun a => a.1.encode) (r := fun a => encodeSigns a.2) (Writes.input src)
  obtain ⟨hq0, hwb0, _⟩ := rawSystem_params_writes hF0
  refine ⟨hq0, hq0.add ((hq0.mul hwb0).add hwb0), ?_, ?_, ?_⟩
  · intro X t u i j hsrc hi hj
    obtain ⟨hF, hg⟩ := read_frame (w := fun x => (u x).1.encode) (r := fun x => encodeSigns (u x).2) hsrc
    have hq := (rawSystem_params_writes hF).1
    have hrs (x : X) : ThresholdEncoding.readSigns (u x).1.q (encodeSigns (u x).2) = (u x).2 := by
      simpa using readSigns_encode (u x).2 []
    exact ⟨(readSign_pos_tests hq hg i j hi hj).check fun x => by simp [completionProgram, Signs.graph, hrs x],
           (readSign_neg_tests hq hg i j hi hj).check fun x => by simp [completionProgram, Signs.graph, hrs x]⟩
  · intro X t u v hsrc hv
    obtain ⟨hF, _⟩ := read_frame (w := fun x => (u x).1.encode) (r := fun x => encodeSigns (u x).2) hsrc
    have hq := (rawSystem_params_writes hF).1
    have hpos := (Counts.constant t 0).lt hq
    have hbit := hv.bit (hq.sub (Counts.constant t 1))
    exact (hpos.and hbit).same fun x => by
      dsimp only [completionProgram, RawSystem.lastBit]
      split_ifs with h
      · have h1 : ∀ (n : Nat) (f : Fin n → Bool) (m : Nat) (hm : m < n),
            (List.ofFn f)[m]?.getD false = f ⟨m, hm⟩ := fun _ _ _ hm => by simp [hm]
        simp only [h, decide_true, Bool.true_and]
        exact h1 _ (v x) ((u x).1.q - 1) (by dsimp [completionProgram]; omega)
      · simp [h]
  · intro X t u i q' y hsrc hi hq' hy
    obtain ⟨hF, hg⟩ := read_frame (w := fun x => (u x).1.encode) (r := fun x => encodeSigns (u x).2) hsrc
    obtain ⟨hq, hwb, _⟩ := rawSystem_params_writes hF
    let pOf (x : X) : History (i x) := fun k => y x ⟨k.val, by have := k.isLt; have hi' := (i x).isLt; dsimp [completionProgram] at hi' ⊢; omega⟩
    let αOf (x : X) : Transcript ((u x).1.q * (u x).1.witnessBits) := fun k =>
      y x ⟨(u x).1.q + k.val, by have := k.isLt; dsimp [completionProgram]; omega⟩
    let wOf (x : X) : Transcript (u x).1.witnessBits := fun k =>
      y x ⟨(u x).1.q + (u x).1.q * (u x).1.witnessBits + k.val, by have := k.isLt; dsimp [completionProgram]; omega⟩
    have hpW : Writes t (fun x => List.ofFn (pOf x)) := (hy.take hi).eq fun x => by
      apply List.ext_getElem
      · rw [List.length_take, List.length_ofFn, List.length_ofFn]
        dsimp only [completionProgram]
        have hi' : (i x).val < (u x).1.q := (i x).isLt; omega
      · intro k _ _; simp [pOf]
    have hαW : Writes t (fun x => List.ofFn (αOf x)) := ((hy.drop hq).take (hq.mul hwb)).eq fun x => by
      apply List.ext_getElem
      · rw [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn]
        dsimp only [completionProgram]; omega
      · intro k _ _; simp [αOf]
    have hwW : Writes t (fun x => List.ofFn (wOf x)) :=
      ((hy.drop (hq.add (hq.mul hwb))).take hwb).eq fun x => by
        apply List.ext_getElem
        · rw [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn]
          dsimp only [completionProgram]; omega
        · intro k _ _; simp [wOf]
    have hcert := prefixCertified_checks hF i hi pOf hpW αOf hαW
    have hle := localLE_checks hq hg i hi pOf q' hpW hq'
    have hev := evalRawVerify_tests hF i hi pOf hpW wOf hwW
    exact ((hcert.and hle).and hev.isTrue).same fun x => Bool.eq_iff_iff.mpr (by
      simp only [completionProgram, Bool.and_eq_true, decide_eq_true_eq, and_assoc]; rfl)

theorem completion_rank_invariant {q k : Nat} {G : SignedDAG q} {F H : System q}
    {g : Transcript q → Bool} (hRV : RelativeValid G F) (hH : Respects G H)
    (hSame : SameCertificates F H) :
    RankAtLeast G g (Completion G F) k ↔ RankAtLeast G g H k :=
  equivalent_certificates_rank completion_respects hH fun x =>
    (agreement_preserves_prefixes (completion_agrees hRV) x q).symm.trans (hSame x)

/-! ### 2. E5: `Π₂ᴾ`-completeness of `RelValid` -/

theorem relValid_in_piTwo : InPiTwo RelValid := by
  let px : Polynomial Nat := X + (X + (X + (X * X + (X * X + X))))
  let py : Polynomial Nat := X
  let test (bits : List Bool) (x : Transcript (px.eval bits.length))
      (y : Transcript (py.eval bits.length)) : Bool :=
    match hdec : decodeGraphInstance bits with
    | none => true
    | some ⟨F, G⟩ =>
      have hsp := decodeGraphInstance_spec hdec
      have hFl : F.encode.length ≤ bits.length := by
        obtain ⟨gBits, hbits, _, _⟩ := hsp
        rw [hbits, frame, List.length_append, List.length_append]; omega
      have hq : F.q ≤ bits.length := (rawSystem_q_le_len F).trans hFl
      have hw : F.witnessBits ≤ bits.length := (rawSystem_w_le_len F).trans hFl
      let n := bits.length
      have hpx : px.eval bits.length = n + (n + (n + (n * n + (n * n + n)))) := by simp [px, n]
      let iv := (indexOnes.apply false ((List.ofFn x).take n)).length
      if hi : iv < F.q then
        let i : Fin F.q := ⟨iv, hi⟩
        let p : History i := fun k => x ⟨n + k.val, by have := k.isLt; omega⟩
        let q' : History i := fun k => x ⟨2 * n + k.val, by have := k.isLt; omega⟩
        let α : Transcript (F.q * F.witnessBits) := fun k =>
          x ⟨3 * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; dsimp [n] at hpx ⊢; omega⟩
        let β : Transcript (F.q * F.witnessBits) := fun k =>
          x ⟨3 * n + n * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; dsimp [n] at hpx ⊢; omega⟩
        let w1 : Transcript F.witnessBits := fun k =>
          x ⟨3 * n + 2 * (n * n) + k.val, by have := k.isLt; dsimp [n] at hpx ⊢; omega⟩
        let w0 : Transcript F.witnessBits := fun k => y ⟨k.val, by have := k.isLt; simp [py]; omega⟩
        @decide (∀ j : Fin i.val, p j = true →
          (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
            (Fin.append (fun k : Fin j.val => p ⟨k.val, k.isLt.trans j.isLt⟩)
              (AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true)
          (Classical.propDecidable _) &&
        @decide (∀ j : Fin i.val, q' j = true →
          (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
            (Fin.append (fun k : Fin j.val => q' ⟨k.val, k.isLt.trans j.isLt⟩)
              (AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩)) = true)
          (Classical.propDecidable _) &&
        @decide (LocalLE G.graph i p q') (Classical.propDecidable _) &&
        (F.verify i).eval (Fin.append p w1) &&
        !((F.verify i).eval (Fin.append q' w0))
      else false
  have htest_none : ∀ {bits x y}, decodeGraphInstance bits = none → test bits x y = true := by
    intro bits x y hn; dsimp only [test]; split
    · rfl
    · rename_i _ h'; rw [hn] at h'; cases h'
  have htest_some : ∀ {bits x y F G} (hd : decodeGraphInstance bits = some ⟨F, G⟩),
      test bits x y =
        (have hFl : F.encode.length ≤ bits.length := by
           obtain ⟨_, hb, _, _⟩ := decodeGraphInstance_spec hd
           rw [hb, frame, List.length_append, List.length_append]; omega
         have hq : F.q ≤ bits.length := (rawSystem_q_le_len F).trans hFl
         have hw : F.witnessBits ≤ bits.length := (rawSystem_w_le_len F).trans hFl
         let n := bits.length
         have hpx : px.eval bits.length = n + (n + (n + (n * n + (n * n + n)))) := by simp [px, n]
         let iv := (indexOnes.apply false ((List.ofFn x).take n)).length
         if hi : iv < F.q then
           let i : Fin F.q := ⟨iv, hi⟩
           let p : History i := fun k => x ⟨n + k.val, by have := k.isLt; omega⟩
           let q' : History i := fun k => x ⟨2 * n + k.val, by have := k.isLt; omega⟩
           let α : Transcript (F.q * F.witnessBits) := fun k =>
             x ⟨3 * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; dsimp [n] at hpx ⊢; omega⟩
           let β : Transcript (F.q * F.witnessBits) := fun k =>
             x ⟨3 * n + n * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; dsimp [n] at hpx ⊢; omega⟩
           let w1 : Transcript F.witnessBits := fun k =>
             x ⟨3 * n + 2 * (n * n) + k.val, by have := k.isLt; dsimp [n] at hpx ⊢; omega⟩
           let w0 : Transcript F.witnessBits := fun k => y ⟨k.val, by have := k.isLt; simp [py]; omega⟩
           @decide (∀ j : Fin i.val, p j = true →
             (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
               (Fin.append (fun k : Fin j.val => p ⟨k.val, k.isLt.trans j.isLt⟩)
                 (AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true)
             (Classical.propDecidable _) &&
           @decide (∀ j : Fin i.val, q' j = true →
             (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
               (Fin.append (fun k : Fin j.val => q' ⟨k.val, k.isLt.trans j.isLt⟩)
                 (AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩)) = true)
             (Classical.propDecidable _) &&
           @decide (LocalLE G.graph i p q') (Classical.propDecidable _) &&
           (F.verify i).eval (Fin.append p w1) &&
           !((F.verify i).eval (Fin.append q' w0))
         else false) := by
    intro bits x y F G hd; dsimp only [test]; split
    · rename_i h'; rw [hd] at h'; cases h'
    · rename_i F' G' h'; rw [hd] at h'; cases Option.some.inj h'; rfl
  refine UniformTwo.from_tests py px test ?_ ?_
  · let D := Σ bits : List Bool, Transcript (px.eval bits.length) × Transcript (py.eval bits.length)
    let src := fun a : D => beforeInput (beforeInput a.1 a.2.1) a.2.2
    obtain ⟨hux, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
      (r := fun a => List.ofFn a.2.2) (Writes.input src)
    obtain ⟨hb, hx⟩ := read_frame (w := fun a : D => a.1) (r := fun a => List.ofFn a.2.1) hux
    let good (a : D) := (decodeGraphInstance a.1).isSome = true
    refine Writes.decideCases (p := good) ((isValidGraphInstance_tests hb).same fun a => by simp [good]) ?_
      ((Tests.fixed _ true).same fun a =>
        (htest_none (Option.not_isSome_iff_eq_none.mp (by simpa [good] using a.2))).symm)
    have hsb : Writes (fun a : Subtype good => src a.1) (fun a => a.1.1) := hb.reindex Subtype.val
    have hsx : Writes (fun a : Subtype good => src a.1) (fun a => List.ofFn a.1.2.1) := hx.reindex Subtype.val
    have hsy : Writes (fun a : Subtype good => src a.1) (fun a => List.ofFn a.1.2.2) := hy.reindex Subtype.val
    let entry (a : Subtype good) := (decodeGraphInstance a.1.1).get a.2
    have hget0 (a : Subtype good) : decodeGraphInstance a.1.1 = some (entry a) := (Option.some_get a.2).symm
    let gBitsOf (a : Subtype good) := Classical.choose (decodeGraphInstance_spec (hget0 a))
    have hgSpec (a : Subtype good) := Classical.choose_spec (decodeGraphInstance_spec (hget0 a))
    obtain ⟨hF, hgW⟩ := read_frame (w := fun a => (entry a).1.encode) (r := gBitsOf) (hsb.eq fun a => (hgSpec a).1)
    obtain ⟨hq, hwb, _⟩ := rawSystem_params_writes hF
    let iv (a : Subtype good) := (indexOnes.apply false ((List.ofFn a.1.2.1).take a.1.1.length)).length
    have hiv : Counts _ iv := (hsx.take hsb.length).ones
    let inB (a : Subtype good) := iv a < (entry a).1.q
    refine Writes.decideCases (p := inB) ((hiv.lt hq).same fun a => by simp [inB]) ?_
      ((Tests.fixed _ false).same fun a => by
        dsimp only; rw [htest_some (hget0 a.1)]; dsimp only; symm; split
        · rename_i h1; exact (a.2 h1).elim
        · rfl)
    let sub2 : Subtype inB → Subtype good := Subtype.val
    have hF2 : Writes (fun a => src (sub2 a).1) (fun a => (entry (sub2 a)).1.encode) := hF.reindex sub2
    have hg2 : Writes (fun a => src (sub2 a).1) (fun a => gBitsOf (sub2 a)) := hgW.reindex sub2
    have hq2 : Counts (fun a => src (sub2 a).1) (fun a => (entry (sub2 a)).1.q) := hq.reindex sub2
    have hwb2 : Counts (fun a => src (sub2 a).1) (fun a => (entry (sub2 a)).1.witnessBits) := hwb.reindex sub2
    have hsb2 : Writes (fun a => src (sub2 a).1) (fun a => (sub2 a).1.1) := hsb.reindex sub2
    have hsx2 : Writes (fun a => src (sub2 a).1) (fun a => List.ofFn (sub2 a).1.2.1) := hsx.reindex sub2
    have hsy2 : Writes (fun a => src (sub2 a).1) (fun a => List.ofFn (sub2 a).1.2.2) := hsy.reindex sub2
    have hiv2 : Counts (fun a => src (sub2 a).1) (fun a => iv (sub2 a)) := hiv.reindex sub2
    have hFl (a : Subtype inB) : (entry a.1).1.encode.length ≤ a.1.1.1.length := by
      have h : a.1.1.1 = frame (entry a.1).1.encode (gBitsOf a.1) := (hgSpec a.1).1
      rw [h, frame, List.length_append, List.length_append]; omega
    let iOf (a : Subtype inB) : Fin (entry a.1).1.q := ⟨iv a.1, a.2⟩
    let pOf (a : Subtype inB) : History (iOf a) := fun k =>
      a.1.1.2.1 ⟨a.1.1.1.length + k.val, by
        have := (rawSystem_q_le_len _).trans (hFl a); have := k.isLt; have := a.2; simp [px]; omega⟩
    let qOf (a : Subtype inB) : History (iOf a) := fun k =>
      a.1.1.2.1 ⟨2 * a.1.1.1.length + k.val, by
        have := (rawSystem_q_le_len _).trans (hFl a); have := k.isLt; have := a.2; simp [px]; omega⟩
    let αOf (a : Subtype inB) : Transcript ((entry a.1).1.q * (entry a.1).1.witnessBits) := fun k =>
      a.1.1.2.1 ⟨3 * a.1.1.1.length + k.val, by
        have := Nat.mul_le_mul ((rawSystem_q_le_len _).trans (hFl a)) ((rawSystem_w_le_len _).trans (hFl a))
        have := k.isLt; simp [px]; omega⟩
    let βOf (a : Subtype inB) : Transcript ((entry a.1).1.q * (entry a.1).1.witnessBits) := fun k =>
      a.1.1.2.1 ⟨3 * a.1.1.1.length + a.1.1.1.length * a.1.1.1.length + k.val, by
        have := Nat.mul_le_mul ((rawSystem_q_le_len _).trans (hFl a)) ((rawSystem_w_le_len _).trans (hFl a))
        have := k.isLt; simp [px]; omega⟩
    let w1Of (a : Subtype inB) : Transcript (entry a.1).1.witnessBits := fun k =>
      a.1.1.2.1 ⟨3 * a.1.1.1.length + 2 * (a.1.1.1.length * a.1.1.1.length) + k.val, by
        have := (rawSystem_w_le_len _).trans (hFl a); have := k.isLt; simp [px]; omega⟩
    let w0Of (a : Subtype inB) : Transcript (entry a.1).1.witnessBits := fun k =>
      a.1.1.2.2 ⟨k.val, by have := (rawSystem_w_le_len _).trans (hFl a); have := k.isLt; simp [py]; omega⟩
    have hn := hsb2.length
    have hn2 := hn.mul hn
    have hpW : Writes _ (fun a => List.ofFn (pOf a)) := ((hsx2.drop hn).take hiv2).eq fun a => by
      apply List.ext_getElem <;> simp [pOf, iOf, px, sub2]
      have := (rawSystem_q_le_len _).trans (hFl a); have := a.2; omega
    have hqW : Writes _ (fun a => List.ofFn (qOf a)) := ((hsx2.drop ((Counts.constant _ 2).mul hn)).take hiv2).eq fun a => by
      apply List.ext_getElem <;> simp [qOf, iOf, px, sub2]
      have := (rawSystem_q_le_len _).trans (hFl a); have := a.2; omega
    have hαW : Writes _ (fun a => List.ofFn (αOf a)) := ((hsx2.drop ((Counts.constant _ 3).mul hn)).take (hq2.mul hwb2)).eq fun a => by
      apply List.ext_getElem <;> simp [αOf, px, sub2]
      have := Nat.mul_le_mul ((rawSystem_q_le_len _).trans (hFl a)) ((rawSystem_w_le_len _).trans (hFl a)); omega
    have hβW : Writes _ (fun a => List.ofFn (βOf a)) :=
      ((hsx2.drop (((Counts.constant _ 3).mul hn).add hn2)).take (hq2.mul hwb2)).eq fun a => by
        apply List.ext_getElem <;> simp [βOf, px, sub2]
        have := Nat.mul_le_mul ((rawSystem_q_le_len _).trans (hFl a)) ((rawSystem_w_le_len _).trans (hFl a)); omega
    have hw1W : Writes _ (fun a => List.ofFn (w1Of a)) :=
      ((hsx2.drop (((Counts.constant _ 3).mul hn).add ((Counts.constant _ 2).mul hn2))).take hwb2).eq fun a => by
        apply List.ext_getElem <;> simp [w1Of, px, sub2]
        have := (rawSystem_w_le_len _).trans (hFl a); omega
    have hw0W : Writes _ (fun a => List.ofFn (w0Of a)) := (hsy2.take hwb2).eq fun a => by
      apply List.ext_getElem <;> simp [w0Of, py, sub2]
      exact (rawSystem_w_le_len _).trans (hFl a)
    have hc1 := prefixCertified_checks hF2 iOf hiv2 pOf hpW αOf hαW
    have hc2 := prefixCertified_checks hF2 iOf hiv2 qOf hqW βOf hβW
    have hle := localLE_raw_checks hq2 hg2 iOf hiv2 pOf qOf hpW hqW
    have ev1 := evalRawVerify_tests hF2 iOf hiv2 pOf hpW w1Of hw1W
    have ev0 := evalRawVerify_tests hF2 iOf hiv2 qOf hqW w0Of hw0W
    refine (((((hc1.and hc2).and hle).and ev1.isTrue).and ev0.not.isTrue)).same fun a => Bool.eq_iff_iff.mpr ?_
    have hGe : (entry a.1).2 = ThresholdEncoding.readSigns (entry a.1).1.q (gBitsOf a.1) := (hgSpec a.1).2.2
    dsimp only; rw [htest_some (hget0 a.1)]; dsimp only; symm; split
    · simp only [Bool.and_eq_true, decide_eq_true_eq, sub2, iOf, pOf, qOf, αOf, βOf, w1Of, w0Of]
      rw [← hGe]; rfl
    · rename_i h1; exact (h1 a.2).elim
  · intro bits
    cases hdec : decodeGraphInstance bits with
    | none => simp [RelValid, hdec, htest_none hdec]
    | some inst =>
      obtain ⟨F, G⟩ := inst
      have hsp := decodeGraphInstance_spec hdec
      have hFl : F.encode.length ≤ bits.length := by
        obtain ⟨gBits, hbits, _, _⟩ := hsp; rw [hbits, frame, List.length_append, List.length_append]; omega
      have hq : F.q ≤ bits.length := (rawSystem_q_le_len F).trans hFl
      have hw : F.witnessBits ≤ bits.length := (rawSystem_w_le_len F).trans hFl
      have hpx : px.eval bits.length = bits.length + (bits.length + (bits.length +
          (bits.length * bits.length + (bits.length * bits.length + bits.length)))) := by simp [px]
      simp only [RelValid, hdec, Option.some.injEq, exists_eq_left']
      constructor
      · intro hnot
        have hbad : ∃ (i : Fin F.q) (xt yt : Transcript F.q),
            CertifiedBefore F.system xt i.val ∧ CertifiedBefore F.system yt i.val ∧
            LocalLE G.graph i (history xt i) (history yt i) ∧
            F.system i (history xt i) ∧ ¬ F.system i (history yt i) := by
          unfold RelativeValid at hnot; push Not at hnot; exact hnot
        obtain ⟨i, xt, yt, hxt, hyt, hle, ⟨w1, hw1⟩, hno⟩ := hbad
        let p := history xt i
        let q' := history yt i
        obtain ⟨α, hα⟩ := (certifiedBefore_witness_iff F i p).mp ⟨xt, hxt, rfl⟩
        obtain ⟨β, hβ⟩ := (certifiedBefore_witness_iff F i q').mp ⟨yt, hyt, rfl⟩
        let n := bits.length
        let x : Transcript (px.eval n) := fun s =>
          if hs0 : s.val < i.val then true
          else if hs1 : n ≤ s.val ∧ s.val - n < i.val then p ⟨s.val - n, hs1.2⟩
          else if hs2 : 2 * n ≤ s.val ∧ s.val - 2 * n < i.val then q' ⟨s.val - 2 * n, hs2.2⟩
          else if hs3 : 3 * n ≤ s.val ∧ s.val - 3 * n < F.q * F.witnessBits then α ⟨s.val - 3 * n, hs3.2⟩
          else if hs4 : 3 * n + n * n ≤ s.val ∧ s.val - (3 * n + n * n) < F.q * F.witnessBits then
            β ⟨s.val - (3 * n + n * n), hs4.2⟩
          else if hs5 : 3 * n + 2 * (n * n) ≤ s.val ∧
              s.val - (3 * n + 2 * (n * n)) < F.witnessBits then
            w1 ⟨s.val - (3 * n + 2 * (n * n)), hs5.2⟩
          else false
        have htake : (List.ofFn x).take n = List.replicate i.val true ++ false :: List.replicate (n - i.val - 1) false := by
          apply List.ext_getElem
          · simp [hpx, n]; have := i.isLt; omega
          · intro s hs1 _
            have hslt : s < n := by simp [hpx, n] at hs1; omega
            rw [List.getElem_take, List.getElem_ofFn]
            by_cases hsi : s < i.val
            · simp [x, hsi, List.getElem_append_left]
            · rw [List.getElem_append_right (by simp; omega)]
              have hpxn : px.eval n = n + (n + (n + (n * n + (n * n + n)))) := hpx
              have hxF : x ⟨s, by omega⟩ = false := by
                simp only [x, hsi, ↓reduceDIte, show ¬ (n ≤ s ∧ s - n < i.val) by omega,
                  show ¬ (2 * n ≤ s ∧ s - 2 * n < i.val) by omega,
                  show ¬ (3 * n ≤ s ∧ s - 3 * n < F.q * F.witnessBits) by omega,
                  show ¬ (3 * n + n * n ≤ s ∧ s - (3 * n + n * n) < F.q * F.witnessBits) by omega,
                  show ¬ (3 * n + 2 * (n * n) ≤ s ∧ s - (3 * n + 2 * (n * n)) < F.witnessBits) by omega]
              rw [hxF]
              cases hs' : s - i.val with
              | zero => simp [hs']
              | succ m => simp [hs']
        have hones : (indexOnes.apply false ((List.ofFn x).take n)).length = i.val := by
          rw [htake, show List.replicate i.val true ++ false :: List.replicate (n - i.val - 1) false =
              unary i.val ++ List.replicate (n - i.val - 1) false by simp [unary],
            first_ones, List.length_replicate]
        refine ⟨x, fun y => ?_⟩
        rw [htest_some hdec]; dsimp only
        have hqn : F.q ≤ n := hq
        have hwn : F.witnessBits ≤ n := hw
        have hqm : F.q * F.witnessBits ≤ n * n := Nat.mul_le_mul hqn hwn
        have hpxn : px.eval n = n + (n + (n + (n * n + (n * n + n)))) := hpx
        have hpE : (fun k : Fin i.val => x ⟨n + k.val, by have := k.isLt; have := i.isLt; omega⟩) = p := funext fun k => by
          simp [x, show ¬ n + k.val < i.val by have := i.isLt; omega, k.isLt]
        have hqE : (fun k : Fin i.val => x ⟨2 * n + k.val, by have := k.isLt; have := i.isLt; omega⟩) = q' := funext fun k => by
          simp [x, show ¬ 2 * n + k.val < i.val by have := i.isLt; omega,
            show ¬ (n ≤ 2 * n + k.val ∧ 2 * n + k.val - n < i.val) by have := i.isLt; omega, k.isLt]
        have hαE : (fun k : Fin (F.q * F.witnessBits) => x ⟨3 * n + k.val, by have := k.isLt; omega⟩) = α := funext fun k => by
          simp [x, show ¬ 3 * n + k.val < i.val by have := i.isLt; omega,
            show ¬ (n ≤ 3 * n + k.val ∧ 3 * n + k.val - n < i.val) by have := i.isLt; omega,
            show ¬ (2 * n ≤ 3 * n + k.val ∧ 3 * n + k.val - 2 * n < i.val) by have := i.isLt; omega, k.isLt]
        have hβE : (fun k : Fin (F.q * F.witnessBits) => x ⟨3 * n + n * n + k.val, by have := k.isLt; omega⟩) = β := funext fun k => by
          simp [x, show ¬ 3 * n + n * n + k.val < i.val by have := i.isLt; omega,
            show ¬ (n ≤ 3 * n + n * n + k.val ∧ 3 * n + n * n + k.val - n < i.val) by have := i.isLt; omega,
            show ¬ (2 * n ≤ 3 * n + n * n + k.val ∧ 3 * n + n * n + k.val - 2 * n < i.val) by have := i.isLt; omega,
            show ¬ (3 * n ≤ 3 * n + n * n + k.val ∧ 3 * n + n * n + k.val - 3 * n < F.q * F.witnessBits) by omega, k.isLt]
        have hw1E : (fun k : Fin F.witnessBits => x ⟨3 * n + 2 * (n * n) + k.val, by have := k.isLt; omega⟩) = w1 := funext fun k => by
          simp [x, show ¬ 3 * n + 2 * (n * n) + k.val < i.val by have := i.isLt; omega,
            show ¬ (n ≤ 3 * n + 2 * (n * n) + k.val ∧ 3 * n + 2 * (n * n) + k.val - n < i.val) by have := i.isLt; omega,
            show ¬ (2 * n ≤ 3 * n + 2 * (n * n) + k.val ∧ 3 * n + 2 * (n * n) + k.val - 2 * n < i.val) by have := i.isLt; omega,
            show ¬ (3 * n ≤ 3 * n + 2 * (n * n) + k.val ∧ 3 * n + 2 * (n * n) + k.val - 3 * n < F.q * F.witnessBits) by omega,
            show ¬ (3 * n + n * n ≤ 3 * n + 2 * (n * n) + k.val ∧ 3 * n + 2 * (n * n) + k.val - (3 * n + n * n) < F.q * F.witnessBits) by omega, k.isLt]
        have haux : ∀ (iv' : Nat), iv' = i.val →
            (if hi : iv' < F.q then
              let i' : Fin F.q := ⟨iv', hi⟩
              let p' : History i' := fun k => x ⟨n + k.val, by have := k.isLt; omega⟩
              let q'' : History i' := fun k => x ⟨2 * n + k.val, by have := k.isLt; omega⟩
              let α' : Transcript (F.q * F.witnessBits) := fun k => x ⟨3 * n + k.val, by have := k.isLt; omega⟩
              let β' : Transcript (F.q * F.witnessBits) := fun k => x ⟨3 * n + n * n + k.val, by have := k.isLt; omega⟩
              let w1' : Transcript F.witnessBits := fun k => x ⟨3 * n + 2 * (n * n) + k.val, by have := k.isLt; omega⟩
              let w0' : Transcript F.witnessBits := fun k => y ⟨k.val, by have := k.isLt; simp [py]; omega⟩
              @decide (∀ j : Fin i'.val, p' j = true →
                (F.verify ⟨j.val, j.isLt.trans i'.isLt⟩).eval
                  (Fin.append (fun k : Fin j.val => p' ⟨k.val, k.isLt.trans j.isLt⟩)
                    (AdaptiveSATBlocks.readTable α' ⟨j.val, j.isLt.trans i'.isLt⟩)) = true)
                (Classical.propDecidable _) &&
              @decide (∀ j : Fin i'.val, q'' j = true →
                (F.verify ⟨j.val, j.isLt.trans i'.isLt⟩).eval
                  (Fin.append (fun k : Fin j.val => q'' ⟨k.val, k.isLt.trans j.isLt⟩)
                    (AdaptiveSATBlocks.readTable β' ⟨j.val, j.isLt.trans i'.isLt⟩)) = true)
                (Classical.propDecidable _) &&
              @decide (LocalLE G.graph i' p' q'') (Classical.propDecidable _) &&
              (F.verify i').eval (Fin.append p' w1') &&
              !((F.verify i').eval (Fin.append q'' w0'))
            else false) = true := by
          rintro _ rfl
          rw [dite_eq_left i.isLt]; dsimp only
          have hgoal : ∀ (p' q'' : History ⟨i.val, i.isLt⟩) (α' β' : Transcript (F.q * F.witnessBits)) (w1' : Transcript F.witnessBits),
              p' = p → q'' = q' → α' = α → β' = β → w1' = w1 →
              (@decide (∀ j : Fin i.val, p' j = true →
                (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
                  (Fin.append (fun k : Fin j.val => p' ⟨k.val, k.isLt.trans j.isLt⟩)
                    (AdaptiveSATBlocks.readTable α' ⟨j.val, j.isLt.trans i.isLt⟩)) = true)
                (Classical.propDecidable _) &&
              @decide (∀ j : Fin i.val, q'' j = true →
                (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
                  (Fin.append (fun k : Fin j.val => q'' ⟨k.val, k.isLt.trans j.isLt⟩)
                    (AdaptiveSATBlocks.readTable β' ⟨j.val, j.isLt.trans i.isLt⟩)) = true)
                (Classical.propDecidable _) &&
              @decide (LocalLE G.graph ⟨i.val, i.isLt⟩ p' q'') (Classical.propDecidable _) &&
              (F.verify ⟨i.val, i.isLt⟩).eval (Fin.append p' w1') &&
              !((F.verify ⟨i.val, i.isLt⟩).eval (Fin.append q'' (fun k => y ⟨k.val, by have := k.isLt; simp [py]; omega⟩)))) = true := by
            rintro _ _ _ _ _ rfl rfl rfl rfl rfl
            simp only [Fin.eta, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
            exact ⟨⟨⟨⟨hα, hβ⟩, hle⟩, hw1⟩, Bool.eq_false_iff.mpr fun hy => hno ⟨_, hy⟩⟩
          exact hgoal _ _ _ _ _ hpE hqE hαE hβE hw1E
        exact haux _ hones
      · rintro ⟨x, hx⟩ hrv
        have h0 := hx (fun _ => false)
        rw [htest_some (x := x) (y := fun _ => false) hdec] at h0; dsimp only at h0
        split at h0
        · rename_i hi
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h0
          let i : Fin F.q := ⟨(indexOnes.apply false ((List.ofFn x).take bits.length)).length, hi⟩
          obtain ⟨xt, hxt, hxEq⟩ := (certifiedBefore_witness_iff F i _).mpr ⟨_, h0.1.1.1.1⟩
          obtain ⟨yt, hyt, hyEq⟩ := (certifiedBefore_witness_iff F i _).mpr ⟨_, h0.1.1.1.2⟩
          obtain ⟨w0, hw0⟩ := hrv i xt yt hxt hyt (by simpa [hxEq, hyEq] using h0.1.1.2)
            ⟨_, by simpa [hxEq] using h0.1.2⟩
          let y : Transcript (py.eval bits.length) := fun s =>
            if hs : s.val < F.witnessBits then w0 ⟨s.val, hs⟩ else false
          have hy := hx y
          rw [htest_some (x := x) (y := y) hdec] at hy; dsimp only at hy
          split at hy
          · rename_i hi'
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
            have hw0E : (fun k : Fin F.witnessBits => y ⟨k.val, by have := k.isLt; simp [py]; omega⟩) = w0 :=
              funext fun k => by simp [y, k.isLt]
            have : (F.verify i).eval (Fin.append (history yt i) w0) = false := by
              rw [hyEq, ← hw0E]; exact hy.2
            rw [hw0] at this; cases this
          · rename_i hni; exact (hni hi).elim
        · cases h0

theorem relValid_piTwo_hard {L : List Bool → Prop} (hL : InPiTwo L) :
    ManyOneReduces L RelValid := by
  obtain ⟨G, hG⟩ := controlGraph_piTwo_hard hL
  refine ⟨G, fun w => ?_⟩
  obtain ⟨F, sg, hgw, _, hRV⟩ := hG w
  rw [hgw, RelValid, decodeGraphInstance_encode]
  simpa using hRV

/-! ### 3. E5: Non-uniqueness of minimum RV graphs (and intersection fails RV) -/

theorem nonUnique_two_minima :
    nonUniqueG1 ≠ nonUniqueG2 ∧
    RelativeValid nonUniqueG1.graph nonUniqueRaw.system ∧
    RelativeValid nonUniqueG2.graph nonUniqueRaw.system ∧
    signCount nonUniqueG1 = 6 ∧
    signCount nonUniqueG2 = 6 ∧
    (∀ G : Signs 4, RelativeValid G.graph nonUniqueRaw.system → 6 ≤ signCount G) ∧
    ¬ RelativeValid (interSigns nonUniqueG1 nonUniqueG2).graph nonUniqueRaw.system := by
  have hneq : nonUniqueG1 ≠ nonUniqueG2 := by
    intro e
    have := congrArg (fun S : Signs 4 => S.negative 3 ⟨0, by decide⟩) e
    simp [nonUniqueG1, nonUniqueG2] at this
  have hrv1 : RelativeValid nonUniqueG1.graph nonUniqueRaw.system := by
    intro i x y hx hy hle hfx
    fin_cases i <;> dsimp at hle hfx hy ⊢
    · exact ⟨fun k => k.elim0, rfl⟩
    · exact ⟨fun k => k.elim0, rfl⟩
    · have h0 : x 0 = y 0 := Bool.eq_iff_iff.mpr ⟨(hle ⟨0, by decide⟩).1 rfl, (hle ⟨0, by decide⟩).2 rfl⟩
      have h1 : x 1 = y 1 := Bool.eq_iff_iff.mpr ⟨(hle ⟨1, by decide⟩).1 rfl, (hle ⟨1, by decide⟩).2 rfl⟩
      convert hfx using 1; funext j; fin_cases j <;> (first | exact h0.symm | exact h1.symm)
    · have h2t : x 2 = true ∧ x 0 = false ∧ x 1 = false := by
        obtain ⟨_, hw⟩ := hfx
        simp [nonUniqueRaw, BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_both,
          UnboundedFormula.eval_neg, UnboundedFormula.eval_input, Fin.append, Fin.addCases, history] at hw
        exact ⟨hw.1, hw.2.1, hw.2.2⟩
      have hy2 : y 2 = true := (hle ⟨2, by decide⟩).1 rfl h2t.1
      have hy0 : y 0 = false := by
        cases h : y 0
        · rfl
        · have : x 0 = true := (hle ⟨0, by decide⟩).2 rfl h; rw [h2t.2.1] at this; cases this
      have hyEq : y 0 = y 1 := by
        obtain ⟨_, hw⟩ := hy 2 (by decide) hy2
        simp [nonUniqueRaw, BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_agree,
          UnboundedFormula.eval_input, Fin.append, Fin.addCases, history] at hw
        exact hw
      have hy1 : y 1 = false := hyEq.symm.trans hy0
      refine ⟨fun k => k.elim0, ?_⟩
      simp [nonUniqueRaw, BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_both,
        UnboundedFormula.eval_neg, UnboundedFormula.eval_input, Fin.append, Fin.addCases,
        history, hy2, hy0, hy1]
  have hrv2 : RelativeValid nonUniqueG2.graph nonUniqueRaw.system := by
    intro i x y hx hy hle hfx
    fin_cases i <;> dsimp at hle hfx hy ⊢
    · exact ⟨fun k => k.elim0, rfl⟩
    · exact ⟨fun k => k.elim0, rfl⟩
    · have h0 : x 0 = y 0 := Bool.eq_iff_iff.mpr ⟨(hle ⟨0, by decide⟩).1 rfl, (hle ⟨0, by decide⟩).2 rfl⟩
      have h1 : x 1 = y 1 := Bool.eq_iff_iff.mpr ⟨(hle ⟨1, by decide⟩).1 rfl, (hle ⟨1, by decide⟩).2 rfl⟩
      convert hfx using 1; funext j; fin_cases j <;> (first | exact h0.symm | exact h1.symm)
    · have h2t : x 2 = true ∧ x 0 = false ∧ x 1 = false := by
        obtain ⟨_, hw⟩ := hfx
        simp [nonUniqueRaw, BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_both,
          UnboundedFormula.eval_neg, UnboundedFormula.eval_input, Fin.append, Fin.addCases, history] at hw
        exact ⟨hw.1, hw.2.1, hw.2.2⟩
      have hy2 : y 2 = true := (hle ⟨2, by decide⟩).1 rfl h2t.1
      have hy1 : y 1 = false := by
        cases h : y 1
        · rfl
        · have : x 1 = true := (hle ⟨1, by decide⟩).2 rfl h; rw [h2t.2.2] at this; cases this
      have hyEq : y 0 = y 1 := by
        obtain ⟨_, hw⟩ := hy 2 (by decide) hy2
        simp [nonUniqueRaw, BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_agree,
          UnboundedFormula.eval_input, Fin.append, Fin.addCases, history] at hw
        exact hw
      have hy0 : y 0 = false := hyEq.trans hy1
      refine ⟨fun k => k.elim0, ?_⟩
      simp [nonUniqueRaw, BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_both,
        UnboundedFormula.eval_neg, UnboundedFormula.eval_input, Fin.append, Fin.addCases,
        history, hy2, hy0, hy1]
  have hc1 : signCount nonUniqueG1 = 6 := by decide
  have hc2 : signCount nonUniqueG2 = 6 := by decide
  have hcert2 : ∀ x : Transcript 4, CertifiedBefore nonUniqueRaw.system x 2 := by
    intro x j hj _; fin_cases j
    · exact ⟨fun k => k.elim0, rfl⟩
    · exact ⟨fun k => k.elim0, rfl⟩
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  have hmin : ∀ G : Signs 4, RelativeValid G.graph nonUniqueRaw.system → 6 ≤ signCount G := by
    intro G hG
    let mkT (a b c : Bool) : Transcript 4 := ![a, b, c, false]
    have hp20 : G.positive 2 ⟨0, by decide⟩ = true := by
      by_contra h
      have hf := hG 2 (mkT true true false) (mkT false true false) (hcert2 _) (hcert2 _)
        (fun j => by fin_cases j <;> simp [Signs.graph, mkT, history]; exact Bool.eq_false_iff.mpr h)
        ⟨fun k => k.elim0, by decide⟩
      obtain ⟨w, hw⟩ := hf; rw [show w = Fin.elim0 from funext fun k => k.elim0] at hw; revert hw; decide
    have hn20 : G.negative 2 ⟨0, by decide⟩ = true := by
      by_contra h
      have hf := hG 2 (mkT false false false) (mkT true false false) (hcert2 _) (hcert2 _)
        (fun j => by fin_cases j <;> simp [Signs.graph, mkT, history]; exact Bool.eq_false_iff.mpr h)
        ⟨fun k => k.elim0, by decide⟩
      obtain ⟨w, hw⟩ := hf; rw [show w = Fin.elim0 from funext fun k => k.elim0] at hw; revert hw; decide
    have hp21 : G.positive 2 ⟨1, by decide⟩ = true := by
      by_contra h
      have hf := hG 2 (mkT true true false) (mkT true false false) (hcert2 _) (hcert2 _)
        (fun j => by fin_cases j <;> simp [Signs.graph, mkT, history]; exact Bool.eq_false_iff.mpr h)
        ⟨fun k => k.elim0, by decide⟩
      obtain ⟨w, hw⟩ := hf; rw [show w = Fin.elim0 from funext fun k => k.elim0] at hw; revert hw; decide
    have hn21 : G.negative 2 ⟨1, by decide⟩ = true := by
      by_contra h
      have hf := hG 2 (mkT false false false) (mkT false true false) (hcert2 _) (hcert2 _)
        (fun j => by fin_cases j <;> simp [Signs.graph, mkT, history]; exact Bool.eq_false_iff.mpr h)
        ⟨fun k => k.elim0, by decide⟩
      obtain ⟨w, hw⟩ := hf; rw [show w = Fin.elim0 from funext fun k => k.elim0] at hw; revert hw; decide
    have hc001 : CertifiedBefore nonUniqueRaw.system (mkT false false true) 3 := by
      intro j hj _; fin_cases j
      · exact ⟨fun k => k.elim0, rfl⟩
      · exact ⟨fun k => k.elim0, rfl⟩
      · exact ⟨fun k => k.elim0, by decide⟩
      · exact absurd hj (by decide)
    have hc000 : CertifiedBefore nonUniqueRaw.system (mkT false false false) 3 := by
      intro j hj hxj; fin_cases j
      · exact ⟨fun k => k.elim0, rfl⟩
      · exact ⟨fun k => k.elim0, rfl⟩
      · cases hxj
      · exact absurd hj (by decide)
    have hc111 : CertifiedBefore nonUniqueRaw.system (mkT true true true) 3 := by
      intro j hj _; fin_cases j
      · exact ⟨fun k => k.elim0, rfl⟩
      · exact ⟨fun k => k.elim0, rfl⟩
      · exact ⟨fun k => k.elim0, by decide⟩
      · exact absurd hj (by decide)
    have hp32 : G.positive 3 ⟨2, by decide⟩ = true := by
      by_contra h
      have hf := hG 3 (mkT false false true) (mkT false false false) hc001 hc000
        (fun j => by fin_cases j <;> simp [Signs.graph, mkT, history]; exact Bool.eq_false_iff.mpr h)
        ⟨fun k => k.elim0, by decide⟩
      obtain ⟨w, hw⟩ := hf; rw [show w = Fin.elim0 from funext fun k => k.elim0] at hw; revert hw; decide
    have hn3 : G.negative 3 ⟨0, by decide⟩ = true ∨ G.negative 3 ⟨1, by decide⟩ = true := by
      by_contra h
      have h0 : G.negative 3 ⟨0, by decide⟩ ≠ true := fun e => h (Or.inl e)
      have h1 : G.negative 3 ⟨1, by decide⟩ ≠ true := fun e => h (Or.inr e)
      have hf := hG 3 (mkT false false true) (mkT true true true) hc001 hc111
        (fun j => by fin_cases j <;> simp [Signs.graph, mkT, history] <;> first | exact Bool.eq_false_iff.mpr h0 | exact Bool.eq_false_iff.mpr h1)
        ⟨fun k => k.elim0, by decide⟩
      obtain ⟨w, hw⟩ := hf; rw [show w = Fin.elim0 from funext fun k => k.elim0] at hw; revert hw; decide
    unfold signCount
    rw [Fin.sum_univ_four]
    have s2 : ∑ j : Fin (2 : Fin 4).val, ((if G.positive 2 j = true then 1 else 0) + if G.negative 2 j = true then 1 else 0) = 4 := by
      change ∑ j : Fin 2, _ = 4; rw [Fin.sum_univ_two]
      change ((if G.positive 2 ⟨0, by decide⟩ = true then 1 else 0) + if G.negative 2 ⟨0, by decide⟩ = true then 1 else 0) +
             ((if G.positive 2 ⟨1, by decide⟩ = true then 1 else 0) + if G.negative 2 ⟨1, by decide⟩ = true then 1 else 0) = 4
      rw [hp20, hn20, hp21, hn21]; rfl
    have s3 : 2 ≤ ∑ j : Fin (3 : Fin 4).val, ((if G.positive 3 j = true then 1 else 0) + if G.negative 3 j = true then 1 else 0) := by
      change 2 ≤ ∑ j : Fin 3, _; rw [Fin.sum_univ_three]
      change 2 ≤ ((if G.positive 3 ⟨0, by decide⟩ = true then 1 else 0) + if G.negative 3 ⟨0, by decide⟩ = true then 1 else 0) +
                 ((if G.positive 3 ⟨1, by decide⟩ = true then 1 else 0) + if G.negative 3 ⟨1, by decide⟩ = true then 1 else 0) +
                 ((if G.positive 3 ⟨2, by decide⟩ = true then 1 else 0) + if G.negative 3 ⟨2, by decide⟩ = true then 1 else 0)
      rcases hn3 with hn30 | hn31
      · rw [hp32, hn30]; simp only [↓reduceIte]; omega
      · rw [hp32, hn31]; simp only [↓reduceIte]; omega
    omega
  have hinter : ¬ RelativeValid (interSigns nonUniqueG1 nonUniqueG2).graph nonUniqueRaw.system := by
    intro hG
    have := hmin _ hG
    have h4 : signCount (interSigns nonUniqueG1 nonUniqueG2) = 5 := by decide
    omega
  exact ⟨hneq, hrv1, hrv2, hc1, hc2, hmin, hinter⟩

end NPOracle.SemanticGraph
