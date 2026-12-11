import Theoretical.Reverse.ReverseGameR4Mix
import Theoretical.Rank.KrentelReplay

namespace NPOracle.ReverseGame

open Turing StateTransition Polynomial ThresholdEncoding ActualRankEncoding
  SATQueryCertificate ProjectionBucket BitEmit BitOracleTime BitOracleReplay

/-! ### R4: Threshold languages in `NEXP₂`, `FP^{NEXP₂}` membership, and single-call metric completeness -/

private theorem replay_stack_bound (M : Machine) :
    ∃ B : Nat, ∀ (x past : List Bool) (k : M.base.K),
      ((replay M x past).stk k).length ≤ x.length + past.length * B := by
  let := M.base.kDecidableEq
  obtain ⟨B, hB⟩ := oracle_step_bound M
  refine ⟨B, fun x past => ?_⟩
  have hfold : ∀ (c : M.base.Cfg) (ps : List Bool) (k : M.base.K),
      ((ps.foldl (advance M) c).stk k).length ≤ (c.stk k).length + ps.length * B := by
    intro c ps; induction ps generalizing c with
    | nil => intro k; simp
    | cons b ps ih =>
      intro k
      simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hadv : ((advance M c b).stk k).length ≤ (c.stk k).length + B := by
        rcases c with ⟨l, r, t⟩
        cases l with
        | none => simp [advance]
        | some l =>
          let O : List Bool → Bool := fun _ => b
          have hs : M.step O ⟨some l, r, t⟩ = some (advance M ⟨some l, r, t⟩ b) := by
            simp [Machine.step, advance, instruction, O, FinTM2.step, TM2.step]
            cases M.calls l <;> rfl
          exact hB O _ _ k hs
      exact (ih _ k).trans (by omega)
  intro k
  refine (hfold (initial M x) past k).trans ?_
  have hinit : ((initial M x).stk k).length ≤ x.length := by
    by_cases hk : k = M.base.k₀
    · subst hk; rw [initial, BitMachineCompose.init_at M.base]; simp
    · rw [initial, BitMachineCompose.init_else M.base _ hk]; simp
  omega

private theorem query_length_bound (M : Machine) :
    ∃ B : Nat, ∀ (x past : List Bool),
      (BitOracleReplayTM.result M false (replay M x past)).length ≤ x.length + past.length * B := by
  obtain ⟨B, hB⟩ := replay_stack_bound M
  refine ⟨B, fun x past => ?_⟩
  simpa [BitOracleReplayTM.result, query] using hB x past M.queryStack

private theorem threshold_lang_in_nexp_gen (M : Machine) {L : List Bool → Prop}
    (hL : NondeterministicTime.NEXP₂ L) (time : Polynomial Nat) (withBit : Bool) :
    NondeterministicTime.NEXP₂ (fun w =>
      let t x := time.eval x.length
      let kLen x := if withBit then t x + 1 else t x
      ∃ (x : List Bool) (k : Transcript (kLen x)),
        w = thresholdQueryWord (kLen x) x k ∧
        ∃ v : Transcript (t x),
          Certified (guarded M L x (t x)) v ∧
          binaryValue k ≤
            if withBit then 2 * binaryValue v +
              (if (((replay M x (List.ofFn v)).stk M.base.k₁).map M.outputAlphabet).headD false then 0 else 1)
            else binaryValue v) := by
  obtain ⟨VL, wLenL, hVL_tot, hVL_comp, hVL_sound⟩ := nexp_has_poly_verifier hL
  obtain ⟨Bq, hBq⟩ := query_length_bound M
  obtain ⟨hokF, hw, hwit⟩ := (Writes.input id).readFrame_parts
  obtain ⟨hokW, hx, hkPad⟩ := hw.readFrame_parts
  obtain ⟨hokWit, hv, hwsRaw⟩ := hwit.readFrame_parts
  let tOf : List Bool → Nat := fun u =>
    time.eval (((readFrame (((readFrame u).map Prod.fst).getD [])).map Prod.fst).getD []).length
  let kLenOf : List Bool → Nat := fun u => if withBit then tOf u + 1 else tOf u
  have ht : Counts id tOf := hx.length.eval time
  have hkLen : Counts id kLenOf := if h : withBit then (ht.add (Counts.constant id 1)).same fun _ => by simp [kLenOf, h]
    else ht.same fun _ => by simp [kLenOf, h]
  have hkPadLen := hkPad.length.equal (hkLen.add (Counts.constant id 2))
  have hkPadTail := tests_list_eq (hkPad.drop hkLen) (Writes.fixed id [false, false])
  have hkBits := hkPad.take hkLen
  have hvLen := hv.length.equal ht
  obtain ⟨hflOk, hwsTab, hflSuf⟩ := Writes.readFrameList_parts ht hwsRaw
  have hsuf0 := hflSuf.length.equal (Counts.constant id 0)
  have hout := BitOracleReplay.full_writer M hx hv
  have hrhsBits : Writes id (fun u =>
      let vBits := ((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD []
      let xBits := ((readFrame (((readFrame u).map Prod.fst).getD [])).map Prod.fst).getD []
      if withBit then vBits ++ [!(((replay M xBits vBits).stk M.base.k₁).map M.outputAlphabet).headD false]
      else vBits) := by
    cases withBit
    · exact hv
    · exact hv.append (hout.head.not)
  have hwid : Counts id (fun u => max ((((readFrame (((readFrame u).map Prod.fst).getD [])).map Prod.snd).getD []).take (kLenOf u)).length
      ((if withBit then ((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD [] ++
          [!(((replay M (((readFrame (((readFrame u).map Prod.fst).getD [])).map Prod.fst).getD [])
            (((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD [])).stk M.base.k₁).map M.outputAlphabet).headD false]
        else ((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD []).length) + 1) :=
    (Counts.max hkBits.length hrhsBits.length).add (Counts.constant id 1)
  have hkLow := Writes.lowBits_resize hwid hkBits.lowBits_of_bigEndian fun _ => binary_bound _
  have hrLow := Writes.lowBits_resize hwid hrhsBits.lowBits_of_bigEndian fun _ => binary_bound _
  have hle : Tests id (fun u => decide (readNat (((((readFrame (((readFrame u).map Prod.fst).getD [])).map Prod.snd).getD []).take (kLenOf u))) ≤
      readNat (if withBit then ((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD [] ++
          [!(((replay M (((readFrame (((readFrame u).map Prod.fst).getD [])).map Prod.fst).getD [])
            (((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD [])).stk M.base.k₁).map M.outputAlphabet).headD false]
        else ((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD []))) := by
    refine (lowBits_lt hrLow hkLow
      (fun u => (binary_bound _).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_le (Nat.le_max_right _ _))))
      (fun u => (binary_bound _).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_le (Nat.le_max_left _ _))))).not.same fun u => by
        apply Bool.eq_iff_iff.mpr; simp
  let wsList : List Bool → List (List Bool) := fun u =>
    ((readFrameList (tOf u) (((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.snd).getD [])).map Prod.fst).getD []
  have hwsLen : Counts id (fun u => (wsList u).length) :=
    (Counts.ite hflOk ht (Counts.constant id 0)).same fun u => by
      have aux : ∀ o : Option (List (List Bool) × List Bool),
          o = readFrameList (tOf u) (((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.snd).getD []) →
          (if o.isSome = true then tOf u else 0) = ((o.map Prod.fst).getD []).length := by
        rintro (_ | p) hp
        · rfl
        · exact (readFrameList_length hp.symm).symm
      exact aux _ rfl
  have hwsTab' : Writes id (fun u => BitEmit.table (wsList u)) := hwsTab.eq fun u => by
    dsimp [wsList, tOf, id_eq]; cases readFrameList _ _ <;> rfl
  let S := rowInput id tOf
  have hi := Counts.column id tOf
  have hvi := (hv.row tOf).bit hi
  have hpre := (hv.row tOf).take hi
  have hflag := Batch.history_flag M (hx.row tOf) hpre
  have hqword := Batch.result_writer M (hx.row tOf) hpre false
  have hwi := (hwsTab'.row tOf).wordAt (hwsLen.row tOf) hi
  have hvcheck := ((hqword.pair hwi).map ⟨VL, rfl⟩).head
  have hcert := Tests.every ht (fun u i =>
      !((((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD [])[i.val]?.getD false) ||
      ((M.queryAt (replay M (((readFrame (((readFrame u).map Prod.fst).getD [])).map Prod.fst).getD [])
        ((((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD []).take i.val))).isSome &&
       (VL.generate (frame
          (BitOracleReplayTM.result M false (replay M
            (((readFrame (((readFrame u).map Prod.fst).getD [])).map Prod.fst).getD [])
            ((((readFrame (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD []).take i.val)))
          ((wsList u)[i.val]?.getD []))).headD false))
    (hvi.not.or (hflag.and hvcheck))
  have hhdr := ((hokF.and hokW).and hokWit).and (((hkPadLen.and hkPadTail).and hvLen).and ((hflOk.and hsuf0).and hle))
  obtain ⟨V, hV⟩ := hhdr.and hcert
  dsimp only [id_eq] at hV
  let qPoly : Polynomial Nat := X + C Bq * time
  let wPoly : Polynomial Nat := C 2 * wLenL.comp qPoly + C 2 * time + C 4
  refine nexp_of_poly_verifier V wPoly (fun w hwT => ?_) (fun w wit hacc => ?_)
  · dsimp only at hwT
    obtain ⟨x, k, rfl, v, hv_cert, hkv⟩ := hwT
    let t := time.eval x.length
    have hx_le : x.length ≤ (thresholdQueryWord (if withBit then t + 1 else t) x k).length := by
      simp only [thresholdQueryWord, frame, List.length_append, unary_length]; omega
    classical
    let wsFn : Fin t → List Bool := fun i =>
      if h : v i = true then
        let c := replay M x ((List.ofFn v).take i.val)
        have hqL : L (BitOracleReplayTM.result M false c) := by
          have hg := hv_cert i i.isLt h
          simpa [guarded, AdaptiveSATBlocks.history_word, c, BitOracleReplayTM.result, query] using hg.2
        Classical.choose (hVL_comp _ hqL)
      else []
    let wit := frame (List.ofFn v) (BitEmit.table (List.ofFn wsFn))
    refine ⟨wit, ?_, ?_⟩
    · have hEL : ∀ i : Fin t, (wsFn i).length ≤ 2 ^ wLenL.eval (qPoly.eval (thresholdQueryWord (if withBit then t + 1 else t) x k).length) := by
        intro i; dsimp only [wsFn]
        split
        · rename_i hvi
          have hqL : L (BitOracleReplayTM.result M false (replay M x ((List.ofFn v).take i.val))) := by
            have hg := hv_cert i i.isLt hvi
            simpa [guarded, AdaptiveSATBlocks.history_word, BitOracleReplayTM.result, query] using hg.2
          refine (Classical.choose_spec (hVL_comp _ hqL)).1.trans (Nat.pow_le_pow_right (by omega) (poly_eval_mono wLenL ?_))
          refine (hBq x _).trans ?_
          have ht_le : time.eval x.length ≤ time.eval (thresholdQueryWord (if withBit then t + 1 else t) x k).length :=
            poly_eval_mono time hx_le
          simp only [qPoly, eval_add, eval_mul, eval_C, eval_X, List.length_take, List.length_ofFn, t] at ht_le ⊢
          have : min i.val t ≤ t := Nat.min_le_right _ _
          nlinarith
        · exact Nat.zero_le _
      set EL := wLenL.eval (qPoly.eval (thresholdQueryWord (if withBit then t + 1 else t) x k).length)
      have htl := table_length_le (List.ofFn wsFn) (2 ^ EL) (fun y hy => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy; exact hEL i)
      rw [List.length_ofFn] at htl
      have hwl : wit.length ≤ (2 * t + 1) + t * (2 * 2 ^ EL + 1) := by
        simp only [wit, frame, List.length_append, unary_length, List.length_ofFn]; omega
      have ht2 : t ≤ 2 ^ time.eval (thresholdQueryWord (if withBit then t + 1 else t) x k).length :=
        (poly_eval_mono time hx_le).trans Nat.lt_two_pow_self.le
      set T := time.eval (thresholdQueryWord (if withBit then t + 1 else t) x k).length
      have hpe : wPoly.eval (thresholdQueryWord (if withBit then t + 1 else t) x k).length = 2 * EL + 2 * T + 4 := by
        simp [wPoly, EL, T, Polynomial.eval_comp]
      rw [hpe]
      have h1 : 1 ≤ 2 ^ EL := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
      have hpow : 2 ^ (2 * EL + 2 * T + 4) = 16 * (2 ^ EL * 2 ^ EL) * (2 ^ T * 2 ^ T) := by
        rw [Nat.pow_add, Nat.pow_add, Nat.two_mul, Nat.pow_add, Nat.two_mul, Nat.pow_add]; ring
      have hmul : t * (2 * 2 ^ EL + 1) ≤ 2 ^ T * (2 * 2 ^ EL + 1) := Nat.mul_le_mul_right _ ht2
      have hsq1 : 2 ^ EL ≤ 2 ^ EL * 2 ^ EL := Nat.le_mul_of_pos_right _ h1
      have hsq2 : 2 ^ T ≤ 2 ^ T * 2 ^ T := Nat.le_mul_of_pos_right _ h2
      have hsq3 : 2 ^ T * 2 ^ EL ≤ (2 ^ EL * 2 ^ EL) * (2 ^ T * 2 ^ T) := by
        rw [Nat.mul_comm (2 ^ T) (2 ^ EL)]; exact Nat.mul_le_mul hsq1 hsq2
      have hsq4 : 2 ^ T ≤ (2 ^ EL * 2 ^ EL) * (2 ^ T * 2 ^ T) :=
        hsq2.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos h1 h1))
      have hsq5 : 1 ≤ (2 ^ EL * 2 ^ EL) * (2 ^ T * 2 ^ T) := h2.trans hsq4
      linarith
    · rw [hV (frame (thresholdQueryWord (if withBit then t + 1 else t) x k) wit), List.headD_cons]
      have ht_eq : tOf (frame (thresholdQueryWord (if withBit then t + 1 else t) x k) wit) = t := by
        simp [tOf, thresholdQueryWord, readFrame_encode, t]
      have hfl : readFrameList t (BitEmit.table (List.ofFn wsFn)) = some (List.ofFn wsFn, []) := by
        have := readFrameList_table (List.ofFn wsFn) []; rwa [List.length_ofFn, List.append_nil] at this
      have hrhs_val : readNat (if withBit then List.ofFn v ++
            [!(((replay M x (List.ofFn v)).stk M.base.k₁).map M.outputAlphabet).headD false]
          else List.ofFn v) =
          if withBit then 2 * binaryValue v +
            (if (((replay M x (List.ofFn v)).stk M.base.k₁).map M.outputAlphabet).headD false then 0 else 1)
          else binaryValue v := by
        cases withBit
        · exact readNat_ofFn v
        · simp only [ite_true, readNat_append, readNat_ofFn, List.length_singleton, Nat.pow_one]
          cases (((replay M x (List.ofFn v)).stk M.base.k₁).map M.outputAlphabet).headD false <;>
            simp [readNat, binaryValue] <;> omega
      simp only [tOf, kLenOf, thresholdQueryWord, wit, readFrame_encode, Option.isSome_some, Option.map_some,
        Option.getD_some, List.length_append, List.length_ofFn, List.length_cons, List.length_nil,
        t, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
        beq_self_eq_true, decide_true, Bool.true_and, hfl, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by rw [readNat_ofFn, hrhs_val]; exact hkv, fun i => ?_⟩
      have hi_lt : i.val < t := by
        simpa [tOf, thresholdQueryWord, wit, readFrame_encode] using ht_eq ▸ i.isLt
      let j : Fin t := ⟨i.val, hi_lt⟩
      change !((List.ofFn v)[j.val]?.getD false) ||
        ((M.queryAt (replay M x ((List.ofFn v).take j.val))).isSome &&
         (VL.generate (frame (BitOracleReplayTM.result M false (replay M x ((List.ofFn v).take j.val)))
           ((wsList (frame (frame x (List.ofFn k ++ [false, false])) (frame (List.ofFn v) (BitEmit.table (List.ofFn wsFn)))))[j.val]?.getD []))).headD false) = true
      have hvj : (List.ofFn v)[j.val]?.getD false = v j := by
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt), Option.getD_some, List.getElem_ofFn]
      by_cases hvi_t : v j = true
      · have hg := hv_cert j j.isLt hvi_t
        have hhist : List.ofFn (history v j) = (List.ofFn v).take j.val := AdaptiveSATBlocks.history_word v j
        rw [guarded, hhist] at hg
        have hws_i : (wsList (frame (frame x (List.ofFn k ++ [false, false])) (frame (List.ofFn v) (BitEmit.table (List.ofFn wsFn)))))[j.val]?.getD [] = wsFn j := by
          simp [wsList, tOf, readFrame_encode, t, hfl, j.isLt]
        have hvl_i : (VL.generate (frame (BitOracleReplayTM.result M false (replay M x ((List.ofFn v).take j.val))) (wsFn j))).headD false = true := by
          dsimp only [wsFn]; rw [dite_eq_left hvi_t]
          have hqL : L (BitOracleReplayTM.result M false (replay M x ((List.ofFn v).take j.val))) := by
            simpa [BitOracleReplayTM.result, query] using hg.2
          rw [(Classical.choose_spec (hVL_comp _ hqL)).2]; rfl
        have hflag_i : (M.queryAt (replay M x ((List.ofFn v).take j.val))).isSome = true := hg.1
        rw [hvj, hvi_t, hws_i, hvl_i, hflag_i]; rfl
      · have hvf : v j = false := Bool.eq_false_iff.mpr hvi_t
        rw [hvj, hvf]; rfl
  · rw [hV (frame w wit), List.headD_cons] at hacc
    simp only [tOf, kLenOf, readFrame_encode, Option.isSome_some, Option.map_some, Option.getD_some,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hacc
    obtain ⟨⟨⟨hwOk, hwitOk⟩, ⟨⟨⟨hkpLen, hkpTail⟩, hvLen⟩, ⟨⟨hflOk, hsuf0⟩, hkv⟩⟩⟩, hcert⟩ := hacc
    rcases Option.eq_none_or_eq_some (readFrame w) with h | ⟨⟨x, kPad⟩, hrx⟩
    · rw [h] at hwOk; cases hwOk
    rcases Option.eq_none_or_eq_some (readFrame wit) with h | ⟨⟨vBits, wsRaw⟩, hrw⟩
    · rw [h] at hwitOk; cases hwitOk
    simp only [hrx, hrw, Option.map_some, Option.getD_some] at hkpLen hkpTail hvLen hflOk hsuf0 hkv
    dsimp only at *
    let t := time.eval x.length
    let kLen := if withBit then t + 1 else t
    have hk_tr : (kPad.take kLen).length = kLen := by simp [kLen, t]; omega
    let k : Transcript kLen := fun i => (kPad.take kLen)[i.val]'(by omega)
    have hk_ofFn : List.ofFn k = kPad.take kLen := by apply List.ext_getElem <;> simp [k, hk_tr]
    let v : Transcript t := fun i => vBits[i.val]'(by omega)
    have hv_ofFn : List.ofFn v = vBits := by apply List.ext_getElem <;> simp [v, hvLen, t]
    refine ⟨x, k, ?_, v, ?_, ?_⟩
    · unfold thresholdQueryWord
      rw [hk_ofFn, ← hkpTail, List.take_append_drop]
      exact readFrame_eq_some hrx
    · intro i _ hvi
      have hst := hcert ⟨i.val, by simp [readFrame_encode, hrx]⟩
      have hvi' : vBits[i.val]?.getD false = true := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hvi
      simp only [Option.map_some, Option.getD_some, hrx, hrw, hvi',
        Bool.not_true, Bool.false_or, Bool.and_eq_true] at hst
      have hhist : List.ofFn (history v i) = vBits.take i.val := by
        rw [AdaptiveSATBlocks.history_word, hv_ofFn]
      unfold guarded; rw [hhist]
      refine ⟨hst.1, ?_⟩
      have hqeq : query M (replay M x (vBits.take i.val)) = BitOracleReplayTM.result M false (replay M x (vBits.take i.val)) := rfl
      rw [hqeq]
      rcases hVL_tot (BitOracleReplayTM.result M false (replay M x (vBits.take i.val))) _ with h | h
      · exact hVL_sound _ _ h
      · rw [h] at hst; cases hst.2
    · rw [← readNat_ofFn, hk_ofFn]
      refine hkv.trans_eq ?_
      cases withBit
      · simp only [Bool.false_eq_true, ite_false, ← hv_ofFn, readNat_ofFn]
      · simp only [ite_true, ← hv_ofFn, readNat_append, readNat_ofFn, List.length_singleton, Nat.pow_one]
        cases (((replay M x (List.ofFn v)).stk M.base.k₁).map M.outputAlphabet).headD false <;>
          simp [readNat, binaryValue] <;> omega

theorem r4_threshold_language_in_nexp (M : Machine) {L : List Bool → Prop}
    (hL : NondeterministicTime.NEXP₂ L) (time : Polynomial Nat) :
    NondeterministicTime.NEXP₂ (thresholdLang M L time) :=
  threshold_lang_in_nexp_gen M hL time false

theorem r5_bitThreshold_language_in_nexp (M : Machine) {L : List Bool → Prop}
    (hL : NondeterministicTime.NEXP₂ L) (time : Polynomial Nat) :
    NondeterministicTime.NEXP₂ (bitThresholdLang M L time) :=
  threshold_lang_in_nexp_gen M hL time true

/-! ### `FP^{NEXP₂}` membership for all exact rank, graph, and game functions -/

theorem r4_membership :
    InFPNEXP₂ exactGlobalRank ∧
    InFPNEXP₂ globalRankBits ∧
    InFPNEXP₂ exactActualRank ∧
    InFPNEXP₂ actualRankBits ∧
    InFPNEXP₂ exactSuccinctAlpha ∧
    InFPNEXP₂ exactTotalAlpha ∧
    InFPNEXP₂ exactGameCount ∧
    InFPNEXP₂ exactMinRank ∧
    InFPNEXP₂ exactMinRankBits := by
  have hgb : InFPNEXP₂ globalRankBits := global_exact_polytime
  have hg : InFPNEXP₂ exactGlobalRank := fpnexp_of_metric_reduction r3_metric_global_to_bits hgb
  have hab : InFPNEXP₂ actualRankBits := actual_exact_polytime
  have ha : InFPNEXP₂ exactActualRank := fpnexp_of_metric_reduction r3_metric_actual_to_bits hab
  have hgm : InFPNEXP₂ exactGameCount := fpnexp_of_metric_reduction r3_metric_game_to_global hg
  have htot : InFPNEXP₂ exactTotalAlpha := fpnexp_of_metric_reduction r3_metric_total_to_game hgm
  have hal : InFPNEXP₂ exactSuccinctAlpha := fpnexp_of_metric_reduction r3_metric_alpha_to_total htot
  exact ⟨hg, hgb, ha, hab, hal, htot, hgm, exactMinRank_in_fpnexp, exactMinRankBits_in_fpnexp⟩

/-! ### Single-call metric hardness & completeness (R4) -/

theorem r4_metric_hard_game (hMIP : FeigeLovaszMIP₂) {f : List Bool → List Bool}
    (hf : InFPNEXP₂ f) : Krentel.MetricReduction f exactGameCount := by
  obtain ⟨L, hL, M, time, hM⟩ := hf
  obtain ⟨mip⟩ := hMIP (thresholdLang M L time) (r4_threshold_language_in_nexp M hL time)
  obtain ⟨J, bPoly, _, _, hJ_comp, hJ_val⟩ := r4_uniform_mip_mixture time mip
  let preF : List Bool → List Bool := fun x => encodeGame (J x)
  have hval : ∀ x : List Bool,
      (J x).optCount / 2 ^ bPoly.eval x.length = binaryValue (run (guarded M L x (time.eval x.length))) + 1 := by
    intro x
    let vstar := run (guarded M L x (time.eval x.length))
    refine hJ_val x (binaryValue vstar) (binary_bound vstar) fun k => ?_
    constructor
    · rintro ⟨x', k', heq, v, hv, hkv⟩
      have hrf := congrArg readFrame heq
      simp only [thresholdQueryWord, readFrame_encode, Option.some.injEq, Prod.mk.injEq] at hrf
      obtain ⟨rfl, hk_eq⟩ := hrf
      have hk_e : k = k' := by
        have := List.append_cancel_right hk_eq
        funext i; have := congrArg (fun l => l[i.val]?) this; simpa [i.isLt] using this
      subst hk_e
      by_cases hve : v = vstar
      · rwa [hve] at hkv
      · have hlt := certified_binary_lt (run_spec (guarded M L x (time.eval x.length))) hv hve
        change binaryValue v < binaryValue vstar at hlt; omega
    · intro hle
      exact ⟨x, k, rfl, vstar, runs_certified (run_spec _), hle⟩
  let S : List Bool → List Bool := fun x => frame x (exactGameCount (preF x))
  have hrf := (Writes.input S).readFrame_parts
  have hx : Writes S id := hrf.2.1.eq fun x => by simp [S, readFrame_encode]
  have hm : Writes S (fun x => exactGameCount (preF x)) := hrf.2.2.eq fun x => by simp [S, readFrame_encode]
  have ht := hx.length.eval time
  have hB := hx.length.eval bPoly
  have hqBits := hm.shiftRightBits hB
  have hqVal : ∀ x, readNat (shiftRightBits (exactGameCount (preF x)) (bPoly.eval x.length)) =
      binaryValue (run (guarded M L x (time.eval x.length))) + 1 := by
    intro x; rw [readNat_shiftRightBits]
    simp only [exactGameCount, preF, readGame_encode, readNat_encode]
    exact hval x
  have ht1 := ht.add (Counts.constant S 1)
  have hqLow := Writes.lowBits_resize ht1 hqBits.lowBits_of_bigEndian fun _ => binary_bound _
  have hone : Writes S (fun x => lowBits (time.eval x.length + 1) 1) :=
    (two_pow_writer ht1 (Counts.constant S 0)).eq fun _ => by simp
  have hsub := Writes.lowBits_sub ht1 hqLow hone
    (fun x => by dsimp only [id_eq]; rw [hqVal x]; omega)
    (fun x => by
      dsimp only [id_eq]; rw [hqVal x]; have := binary_bound (run (guarded M L x (time.eval x.length)))
      rw [Nat.pow_succ']; omega)
  have hvLow := Writes.lowBits_resize ht hsub (fun x => by
    dsimp only [id_eq]; rw [hqVal x, Nat.add_sub_cancel]
    have := binary_bound (run (guarded M L x (time.eval x.length)))
    exact this.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  have hvBits : Writes S (fun x => replies M L x (time.eval x.length)) :=
    (hvLow.map BitEmit.reverse).eq fun x => by
      dsimp only [id_eq]; rw [← NegativeSharp.bits, List.reverse_reverse, hqVal x, Nat.add_sub_cancel]
      rw [encode_binaryValue]; rfl
  have hout := BitOracleReplay.full_writer M hx hvBits
  refine metricReduction_on hJ_comp hout fun x => ?_
  obtain ⟨c, hrun, hhalt, hc_out⟩ := hM x
  have hrep := BitOracleReplay.guarded_run M L x (time.eval x.length) c hrun hhalt
  dsimp only [id_eq]; rw [hrep, hc_out]

/-- Single-call metric completeness (R4) under explicit `FeigeLovaszMIP₂`. -/
theorem r4_metric_complete (hMIP : FeigeLovaszMIP₂) :
    MetricCompleteFPNEXP₂ exactGameCount ∧
    MetricCompleteFPNEXP₂ exactGlobalRank ∧
    MetricCompleteFPNEXP₂ globalRankBits ∧
    MetricCompleteFPNEXP₂ exactActualRank ∧
    MetricCompleteFPNEXP₂ actualRankBits ∧
    MetricCompleteFPNEXP₂ exactSuccinctAlpha ∧
    MetricCompleteFPNEXP₂ exactTotalAlpha := by
  have hmem := r4_membership
  have hhard : ∀ {f}, InFPNEXP₂ f → Krentel.MetricReduction f exactGameCount :=
    fun hf => r4_metric_hard_game hMIP hf
  have hglob : ∀ {f}, InFPNEXP₂ f → Krentel.MetricReduction f exactGlobalRank :=
    fun hf => metricReduction_trans (hhard hf) r3_metric_game_to_global
  refine ⟨⟨hmem.2.2.2.2.2.2.1, fun _ hf => hhard hf⟩,
    ⟨hmem.1, fun _ hf => hglob hf⟩,
    ⟨hmem.2.1, fun _ hf => metricReduction_trans (hglob hf) r3_metric_global_to_bits⟩,
    ⟨hmem.2.2.1, fun _ hf => metricReduction_trans (hglob hf) r3_metric_global_to_actual⟩,
    ⟨hmem.2.2.2.1, fun _ hf => metricReduction_trans (metricReduction_trans (hglob hf) r3_metric_global_to_actual)
      r3_metric_actual_to_bits⟩,
    ⟨hmem.2.2.2.2.1, fun _ hf => metricReduction_trans (hglob hf) r3_metric_global_to_alpha⟩,
    ⟨hmem.2.2.2.2.2.1, fun _ hf => metricReduction_trans (metricReduction_trans (hglob hf) r3_metric_global_to_alpha)
      r3_metric_alpha_to_total⟩⟩

theorem r4_metric_complete_minRank (hMIP : FeigeLovaszMIP₂) (P : ProbePreservingCompiler) :
    MetricCompleteFPNEXP₂ exactMinRank ∧ MetricCompleteFPNEXP₂ exactMinRankBits := by
  have hgm : Krentel.MetricReduction exactGameCount exactMinRank := by
    let preF : List Bool → List Bool := fun w =>
      match readGame w with
      | some Γ => ActualRankEncoding.encodeInstance (P.wrap Γ)
      | none => []
    let S := fun w : List Bool => frame w (exactMinRank (preF w))
    have hv : Writes S (fun w => exactMinRank (preF w)) :=
      (Writes.input S).readFrame_parts.2.2.eq fun w => by simp [S, readFrame_encode]
    refine metricReduction_on P.computes (hv.shiftRightBits (Counts.constant S 1)).stripLeadingFalse fun w => ?_
    rw [stripLeadingFalse_readNat, readNat_shiftRightBits]
    unfold exactGameCount exactMinRank; dsimp only [preF]
    cases h : readGame w with
    | none =>
      have hr : ActualRankEncoding.readInstance [] = none := rfl
      rw [hr]; exact encodeNat_zero_eq.symm
    | some Γ =>
      simp only [ActualRankEncoding.readInstance_encode, readNat_encode]
      rw [exactMinRankVal_unique (P.optRank_eq Γ Γ.optCount Γ.optCount_spec)]; simp
  have hmem := r4_membership
  refine ⟨⟨hmem.2.2.2.2.2.2.2.1, fun _ hf => metricReduction_trans (r4_metric_hard_game hMIP hf) hgm⟩,
    ⟨hmem.2.2.2.2.2.2.2.2, fun _ hf => metricReduction_trans (metricReduction_trans (r4_metric_hard_game hMIP hf) hgm)
      r3_metric_minRank_to_bits⟩⟩

theorem r4_threshold_mip (hMIP : FeigeLovaszMIP₂) :
    Nonempty (UniformMIP GlobalRankEncoding.Language) ∧
    Nonempty (UniformMIP ActualRankEncoding.Language) ∧
    Nonempty (UniformMIP MinRankHigh) :=
  ⟨hMIP _ RankNondeterministic.global_in_nexp,
   hMIP _ RankNondeterministic.actual_in_nexp,
   hMIP _ minRankHigh_in_nexp⟩

theorem r4_actualRank_metric_to_global (hMIP : FeigeLovaszMIP₂) :
    Krentel.MetricReduction exactActualRank exactGlobalRank :=
  (r4_metric_complete hMIP).2.1.2 exactActualRank r4_membership.2.2.1

end NPOracle.ReverseGame
