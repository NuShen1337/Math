import Theoretical.Reverse.ReverseGameR5Model
import Theoretical.Reverse.ReverseGameR4

namespace NPOracle.ReverseGame

open Polynomial ThresholdEncoding ActualRankEncoding SATQueryCertificate
  ProjectionBucket BitEmit BitOracleTime BitOracleReplay

/-! ### R5: Variable-index bit-decision completeness (`bitA`, `bitR`, `bitMu`) -/

private theorem readUnary_nil (j : Nat) : readUnary (unary j) = some (j, []) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [unary, List.replicate_succ, List.cons_append, readUnary] at ih ⊢
    rw [ih]; rfl

theorem testBitBigEndian_encodeNat_iff (n j : Nat) :
    testBitBigEndian (encodeNat n) j = true ↔ (n / 2 ^ j) % 2 = 1 := by
  rw [testBitBigEndian_eq, readNat_encode, beq_iff_eq]

theorem bitA_iff (I : GlobalRankEncoding.Instance) (j : Nat) :
    bitA (frame (GlobalRankEncoding.encodeInstance I) (unary j)) ↔
      (exactGlobalRankVal I / 2 ^ j) % 2 = 1 := by
  simp only [bitA, bitAtUnary, readFrame_encode, readUnary_nil, exactGlobalRank,
    GlobalRankEncoding.readInstance_encode, testBitBigEndian_encodeNat_iff]

theorem bitR_iff (I : ActualRankEncoding.Instance) (j : Nat) :
    bitR (frame (ActualRankEncoding.encodeInstance I) (unary j)) ↔
      (exactActualRankVal I / 2 ^ j) % 2 = 1 := by
  simp only [bitR, bitAtUnary, readFrame_encode, readUnary_nil, exactActualRank,
    ActualRankEncoding.readInstance_encode, testBitBigEndian_encodeNat_iff]

theorem bitMu_iff (I : ActualRankEncoding.Instance) (j : Nat) :
    bitMu (frame (ActualRankEncoding.encodeInstance I) (unary j)) ↔
      (exactMinRankVal I / 2 ^ j) % 2 = 1 := by
  simp only [bitMu, bitAtUnary, readFrame_encode, readUnary_nil, exactMinRank,
    ActualRankEncoding.readInstance_encode, testBitBigEndian_encodeNat_iff]

theorem bitABinary_iff (I : GlobalRankEncoding.Instance) (j : Nat) :
    bitABinary (frame (GlobalRankEncoding.encodeInstance I) (encodeNat j)) ↔
      (exactGlobalRankVal I / 2 ^ j) % 2 = 1 := by
  simp only [bitABinary, bitAtBinary, readFrame_encode, readNat_encode, exactGlobalRank,
    GlobalRankEncoding.readInstance_encode, testBitBigEndian_encodeNat_iff]

theorem bitRBinary_iff (I : ActualRankEncoding.Instance) (j : Nat) :
    bitRBinary (frame (ActualRankEncoding.encodeInstance I) (encodeNat j)) ↔
      (exactActualRankVal I / 2 ^ j) % 2 = 1 := by
  simp only [bitRBinary, bitAtBinary, readFrame_encode, readNat_encode, exactActualRank,
    ActualRankEncoding.readInstance_encode, testBitBigEndian_encodeNat_iff]

theorem bitMuBinary_iff (I : ActualRankEncoding.Instance) (j : Nat) :
    bitMuBinary (frame (ActualRankEncoding.encodeInstance I) (encodeNat j)) ↔
      (exactMinRankVal I / 2 ^ j) % 2 = 1 := by
  simp only [bitMuBinary, bitAtBinary, readFrame_encode, readNat_encode, exactMinRank,
    ActualRankEncoding.readInstance_encode, testBitBigEndian_encodeNat_iff]

/-! ### Lowest bit (`j = 0`) is in `P` -/

private def dummyGlobalR5 : GlobalRankEncoding.Instance :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, BooleanCircuit.constant 0 false, 0⟩

private def dummyActualR5 : ActualRankEncoding.Instance :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, BooleanCircuit.constant 0 false, 0⟩

private theorem xor_eq_parity_iff (b₀ b₁ : Bool) (k : Nat) (h : b₁ = Bool.xor b₀ (k % 2 == 1)) :
    k % 2 = 1 ↔ b₀ ≠ b₁ := by
  rw [h]; cases b₀ <;> cases hp : (k % 2 == 1) <;> simp_all

/-- At `j = 0`, the least significant bit of `A`, `R`, and `μ` equals `g(0^q) ≠ g(run)` and is
decidable in deterministic polynomial time. -/
theorem r5_lowest_bit_in_P :
    (∀ I : GlobalRankEncoding.Instance,
      lowestBitA (GlobalRankEncoding.encodeInstance I) ↔
        I.outputCircuit.eval (zeroTranscript I.queries) ≠ I.outputCircuit.eval (fun _ => true)) ∧
    (∀ I : ActualRankEncoding.Instance, Respects I.signs.graph I.system →
      (lowestBitR (ActualRankEncoding.encodeInstance I) ↔
        I.outputCircuit.eval (zeroTranscript I.queries) ≠ I.outputCircuit.eval (run I.system))) ∧
    (∀ I : ActualRankEncoding.Instance,
      lowestBitMu (ActualRankEncoding.encodeInstance I) ↔
        I.outputCircuit.eval (zeroTranscript I.queries) ≠ I.outputCircuit.eval (run I.system)) ∧
    Computes (fun w => [characteristic lowestBitA w]) ∧
    Computes (fun w => [characteristic lowestBitMu w]) := by
  have hA : ∀ I : GlobalRankEncoding.Instance,
      lowestBitA (GlobalRankEncoding.encodeInstance I) ↔
        I.outputCircuit.eval (zeroTranscript I.queries) ≠ I.outputCircuit.eval (fun _ => true) := by
    intro I; unfold lowestBitA; rw [bitA_iff, Nat.pow_zero, Nat.div_one]
    have hro := rank_output (fun _ _ _ _ _ => trivial) (exactGlobalRankVal_spec I)
    change I.outputCircuit.eval (run (topSystem I.queries)) = _ at hro
    rw [run_topSystem] at hro
    exact xor_eq_parity_iff _ _ _ hro
  have hR : ∀ I : ActualRankEncoding.Instance, Respects I.signs.graph I.system →
      (lowestBitR (ActualRankEncoding.encodeInstance I) ↔
        I.outputCircuit.eval (zeroTranscript I.queries) ≠ I.outputCircuit.eval (run I.system)) := by
    intro I hres; unfold lowestBitR; rw [bitR_iff, Nat.pow_zero, Nat.div_one]
    exact xor_eq_parity_iff _ _ _ (rank_output hres (exactActualRankVal_spec I hres))
  have hMu : ∀ I : ActualRankEncoding.Instance,
      lowestBitMu (ActualRankEncoding.encodeInstance I) ↔
        I.outputCircuit.eval (zeroTranscript I.queries) ≠ I.outputCircuit.eval (run I.system) := by
    intro I; unfold lowestBitMu; rw [bitMu_iff, Nat.pow_zero, Nat.div_one]
    exact xor_eq_parity_iff _ _ _ (optimal_rank_output (exactMinRankVal_spec I))
  have hGA : Computes (fun w => [characteristic lowestBitA w]) := by
    apply Writes.computes
    obtain ⟨hok, hq, _, hout, _⟩ := (Writes.input id).readGlobalInstance_parts
    let I := fun w => (GlobalRankEncoding.readInstance w).getD dummyGlobalR5
    have hqI : Counts id (fun w => (I w).queries) := hq.same fun w => by
      dsimp [I, id_eq]; cases GlobalRankEncoding.readInstance w <;> rfl
    have hoI : Writes id (fun w => encodeCircuit (I w).outputCircuit) :=
      (Writes.branch hok hout (Writes.fixed id (encodeCircuit dummyGlobalR5.outputCircuit))).eq fun w => by
        dsimp [I, id_eq]; exact opt_getD_branch _ dummyGlobalR5 _
    have hg0 := Tests.evalCircuit hqI hoI ((Writes.zeros hqI).eq (g := fun w => List.ofFn (zeroTranscript (I w).queries)) fun _ => by
      apply List.ext_getElem <;> simp [zeroTranscript])
    have hg1 := Tests.evalCircuit hqI hoI (Writes.digits hqI (fun _ _ => true) (Tests.fixed _ true))
    refine (hok.and (hg0.xor hg1)).eq fun w => ?_
    congr 1; apply Bool.eq_iff_iff.mpr; simp only [characteristic, decide_eq_true_eq, Bool.and_eq_true, id_eq]
    cases hr : GlobalRankEncoding.readInstance w with
    | none => simp [lowestBitA, bitA, bitAtUnary, exactGlobalRank, hr, readFrame_encode, readUnary_nil, testBitBigEndian]
    | some inst =>
      have hI : I w = inst := by simp [I, hr]
      have hl : lowestBitA w ↔ (inst.outputCircuit.eval (zeroTranscript inst.queries) ^^
          inst.outputCircuit.eval (fun _ => true)) = true := by
        have h1 : lowestBitA w ↔ (exactGlobalRankVal inst / 2 ^ 0) % 2 = 1 := by
          simp only [lowestBitA, bitA, bitAtUnary, readFrame_encode, readUnary_nil, exactGlobalRank, hr,
            testBitBigEndian_encodeNat_iff]
        rw [h1, Nat.pow_zero, Nat.div_one]
        have hro := rank_output (fun _ _ _ _ _ => trivial) (exactGlobalRankVal_spec inst)
        change inst.outputCircuit.eval (run (topSystem inst.queries)) = _ at hro
        rw [run_topSystem] at hro
        rw [xor_eq_parity_iff _ _ _ hro]
        exact (show ∀ a b : Bool, (a ≠ b) ↔ (a ^^ b) = true from by decide) _ _
      generalize I w = J at hI ⊢; subst hI; simp [hl]
  have hGMu : Computes (fun w => [characteristic lowestBitMu w]) := by
    apply Writes.computes
    obtain ⟨hok, hq, _, hloc, hout, _⟩ := (Writes.input id).readActualInstance_parts
    let I := fun w => (ActualRankEncoding.readInstance w).getD dummyActualR5
    have hqI : Counts id (fun w => (I w).queries) := hq.same fun w => by
      dsimp [I, id_eq]; cases ActualRankEncoding.readInstance w <;> rfl
    have hlI : Writes id (fun w => BitEmit.table (List.ofFn fun i => encodeCircuit ((I w).localCircuit i))) :=
      (Writes.branch hok hloc (Writes.fixed id (BitEmit.table (List.ofFn fun i => encodeCircuit (dummyActualR5.localCircuit i))))).eq fun w => by
        dsimp [I, id_eq]; exact opt_getD_branch _ dummyActualR5 _
    have hoI : Writes id (fun w => encodeCircuit (I w).outputCircuit) :=
      (Writes.branch hok hout (Writes.fixed id (encodeCircuit dummyActualR5.outputCircuit))).eq fun w => by
        dsimp [I, id_eq]; exact opt_getD_branch _ dummyActualR5 _
    have hrun := Writes.evalRun hqI hlI
    have hg0 := Tests.evalCircuit hqI hoI ((Writes.zeros hqI).eq (g := fun w => List.ofFn (zeroTranscript (I w).queries)) fun _ => by
      apply List.ext_getElem <;> simp [zeroTranscript])
    have hgr := Tests.evalCircuit hqI hoI hrun
    refine (hok.and (hg0.xor hgr)).eq fun w => ?_
    congr 1; apply Bool.eq_iff_iff.mpr; simp only [characteristic, decide_eq_true_eq, Bool.and_eq_true, id_eq]
    cases hr : ActualRankEncoding.readInstance w with
    | none => simp [lowestBitMu, bitMu, bitAtUnary, exactMinRank, hr, readFrame_encode, readUnary_nil, testBitBigEndian]
    | some inst =>
      have hI : I w = inst := by simp [I, hr]
      have hl : lowestBitMu w ↔ (inst.outputCircuit.eval (zeroTranscript inst.queries) ^^
          inst.outputCircuit.eval (run inst.system)) = true := by
        have h1 : lowestBitMu w ↔ (exactMinRankVal inst / 2 ^ 0) % 2 = 1 := by
          simp only [lowestBitMu, bitMu, bitAtUnary, readFrame_encode, readUnary_nil, exactMinRank, hr,
            testBitBigEndian_encodeNat_iff]
        rw [h1, Nat.pow_zero, Nat.div_one, xor_eq_parity_iff _ _ _ (optimal_rank_output (exactMinRankVal_spec inst))]
        exact (show ∀ a b : Bool, (a ≠ b) ↔ (a ^^ b) = true from by decide) _ _
      generalize I w = J at hI ⊢; subst hI; simp [hl]
  exact ⟨hA, hR, hMu, hGA, hGMu⟩

/-- On valid actual-rank instances satisfying `Respects`, the lowest bit `j = 0` of `R` coincides
with `lowestBitMu` and is therefore decided by the same deterministic polynomial-time generator. -/
theorem r5_lowest_bit_R_promise_P :
    ∃ f : List Bool → List Bool, Computes f ∧
      ∀ I : ActualRankEncoding.Instance, Respects I.signs.graph I.system →
        f (ActualRankEncoding.encodeInstance I) =
          [characteristic lowestBitR (ActualRankEncoding.encodeInstance I)] := by
  refine ⟨fun w => [characteristic lowestBitMu w], r5_lowest_bit_in_P.2.2.2.2, fun I hres => ?_⟩
  apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
  classical
  simp only [characteristic, decide_eq_true_iff]
  exact (r5_lowest_bit_in_P.2.2.1 I).trans (r5_lowest_bit_in_P.2.1 I hres).symm

/-! ### `P^{NEXP₂}` membership -/

theorem bitAtUnary_in_pnexp {f : List Bool → List Bool} (hf : InFPNEXP₂ f) :
    InPNEXP₂ (bitAtUnary f) := by
  let preF : List Bool → List Bool := fun w => ((readFrame w).map Prod.fst).getD []
  have hpre : Computes preF := Writes.computes (Writes.input id).readFrame_parts.2.1
  let S : List Bool → List Bool := fun w => frame w (f (preF w))
  have hrf := (Writes.input S).readFrame_parts
  have hw : Writes S id := hrf.2.1.eq fun w => by simp [S, readFrame_encode]
  have hv : Writes S (fun w => f (preF w)) := hrf.2.2.eq fun w => by simp [S, readFrame_encode]
  obtain ⟨hokF, _, hjU⟩ := hw.readFrame_parts
  have huOk := hjU.readUnary_ok
  have hj := hjU.readUnary_val
  have huRest0 := hjU.readUnary_rest.length.equal (Counts.constant S 0)
  have hbit := hv.testBitBigEndian hj
  refine fpnexp_of_metric_reduction (metricReduction_on hpre (((hokF.and huOk).and huRest0).and hbit) fun w => ?_) hf
  apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr; classical
  simp only [characteristic, bitAtUnary, preF, id_eq]
  have aux : ∀ o : Option (List Bool × List Bool),
      (match o with
      | some (inst, jU) =>
        match readUnary jU with
        | some (j, []) => testBitBigEndian (f inst) j = true
        | _ => False
      | none => False) ↔
      (((o.isSome && (readUnary ((o.map Prod.snd).getD [])).isSome) &&
        decide ((((readUnary ((o.map Prod.snd).getD [])).map Prod.snd).getD []).length = 0)) &&
        testBitBigEndian (f ((o.map Prod.fst).getD [])) (((readUnary ((o.map Prod.snd).getD [])).map Prod.fst).getD 0)) = true := by
    rintro (_ | ⟨inst, jU⟩)
    · simp
    · simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and]
      have auxU : ∀ u : Option (Nat × List Bool),
          (match u with
          | some (j, []) => testBitBigEndian (f inst) j = true
          | _ => False) ↔
          ((u.isSome && decide (((u.map Prod.snd).getD []).length = 0)) &&
            testBitBigEndian (f inst) ((u.map Prod.fst).getD 0)) = true := by
        rintro (_ | ⟨j, _ | ⟨_, _⟩⟩) <;> simp
      exact auxU (readUnary jU)
  exact decide_eq_true_iff.trans (aux (readFrame w))

theorem bitAtBinary_in_pnexp {f : List Bool → List Bool} (hf : InFPNEXP₂ f) :
    InPNEXP₂ (bitAtBinary f) := by
  let preF : List Bool → List Bool := fun w => ((readFrame w).map Prod.fst).getD []
  have hpre : Computes preF := Writes.computes (Writes.input id).readFrame_parts.2.1
  let S : List Bool → List Bool := fun w => frame w (f (preF w))
  have hrf := (Writes.input S).readFrame_parts
  have hw : Writes S id := hrf.2.1.eq fun w => by simp [S, readFrame_encode]
  have hv : Writes S (fun w => f (preF w)) := hrf.2.2.eq fun w => by simp [S, readFrame_encode]
  obtain ⟨hokF, _, hjB⟩ := hw.readFrame_parts
  have hjCan := hjB.stripLeadingFalse
  let len := fun w => (f (preF w)).length
  have hmatch := (Tests.every hv.length (fun w (j : Fin (len w)) =>
      !((encodeNat j.val == stripLeadingFalse (((readFrame w).map Prod.snd).getD [])) &&
        testBitBigEndian (f (preF w)) j.val))
    (((tests_list_eq (Writes.encodeNat_of_counts (Counts.column S len)) (hjCan.row len)).and
      ((hv.row len).testBitBigEndian (Counts.column S len))).not)).not
  refine fpnexp_of_metric_reduction (metricReduction_on hpre (hokF.and hmatch) fun w => ?_) hf
  apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr; classical
  simp only [characteristic, bitAtBinary, preF, id_eq]
  have aux : ∀ o : Option (List Bool × List Bool),
      (match o with
      | some (inst, jB) => testBitBigEndian (f inst) (readNat jB) = true
      | none => False) ↔
      (o.isSome &&
        !decide (∀ j : Fin (f ((o.map Prod.fst).getD [])).length,
          (!(encodeNat j.val == stripLeadingFalse ((o.map Prod.snd).getD []) &&
            testBitBigEndian (f ((o.map Prod.fst).getD [])) j.val)) = true)) = true := by
    rintro (_ | ⟨inst, jB⟩)
    · simp
    · simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and,
        Bool.not_eq_true', decide_eq_false_iff_not, not_forall, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, stripLeadingFalse_readNat]
      constructor
      · intro ht
        have hlt : readNat jB < (f inst).length := by
          unfold testBitBigEndian at ht; by_cases h : readNat jB < (f inst).length
          · exact h
          · simp [h] at ht
        exact ⟨⟨readNat jB, hlt⟩, rfl, ht⟩
      · rintro ⟨j, heq, ht⟩
        have hje : j.val = readNat jB := by have := congrArg readNat heq; simpa [readNat_encode] using this
        rwa [← hje]
  exact decide_eq_true_iff.trans (aux (readFrame w))

theorem r5_membership :
    InPNEXP₂ bitA ∧ InPNEXP₂ bitR ∧ InPNEXP₂ bitMu ∧
    InPNEXP₂ bitABinary ∧ InPNEXP₂ bitRBinary ∧ InPNEXP₂ bitMuBinary := by
  have hm := r4_membership
  exact ⟨bitAtUnary_in_pnexp hm.1, bitAtUnary_in_pnexp hm.2.2.1, bitAtUnary_in_pnexp hm.2.2.2.2.2.2.2.1,
    bitAtBinary_in_pnexp hm.1, bitAtBinary_in_pnexp hm.2.2.1, bitAtBinary_in_pnexp hm.2.2.2.2.2.2.2.1⟩

/-! ### Variable-index `P^{NEXP₂}` completeness (R5) -/

private theorem r5_mix_parity_reduction (hMIP : FeigeLovaszMIP₂) {L' : List Bool → Prop}
    (hL' : InPNEXP₂ L') :
    ∃ (J : List Bool → SuccinctTwoProverGame) (bPoly : Polynomial Nat),
      Computes (fun x => encodeGame (J x)) ∧
      ∀ x : List Bool, L' x ↔ ((2 * (J x).optCount) / 2 ^ (bPoly.eval x.length + 1)) % 2 = 1 := by
  obtain ⟨L, hL, M, time, hM⟩ := hL'
  obtain ⟨mip⟩ := hMIP (bitThresholdLang M L time) (r5_bitThreshold_language_in_nexp M hL time)
  obtain ⟨J, bPoly, _, _, hJ_comp, hJ_val⟩ := r4_uniform_mip_mixture (time + C 1) mip
  refine ⟨J, bPoly, hJ_comp, fun x => ?_⟩
  let t := time.eval x.length
  let vstar := run (guarded M L x t)
  let ystar := (((replay M x (List.ofFn vstar)).stk M.base.k₁).map M.outputAlphabet).headD false
  let ustar := 2 * binaryValue vstar + if ystar then 0 else 1
  have hu_lt : ustar < 2 ^ (t + 1) := by
    have := binary_bound vstar; rw [Nat.pow_succ']; dsimp [ustar]; cases ystar <;> simp <;> omega
  have ht1 : (time + C 1).eval x.length = t + 1 := by simp [t]
  have hdiv : (J x).optCount / 2 ^ bPoly.eval x.length = ustar + 1 := by
    have hJx := hJ_val x
    rw [ht1] at hJx
    refine hJx ustar hu_lt fun k => ?_
    constructor
    · rintro ⟨x', k', heq, v, hv, hkv⟩
      have hrf := congrArg readFrame heq
      simp only [thresholdQueryWord, readFrame_encode, Option.some.injEq, Prod.mk.injEq] at hrf
      obtain ⟨rfl, hk_eq⟩ := hrf
      have hk_e : k = k' := List.ofFn_injective (List.append_cancel_right hk_eq)
      subst hk_e
      by_cases hve : v = vstar
      · rwa [hve] at hkv
      · have hlt : binaryValue v < binaryValue vstar := certified_binary_lt (run_spec (guarded M L x t)) hv hve
        dsimp [ustar]; split at hkv <;> split <;> omega
    · intro hle
      exact ⟨x, k, rfl, vstar, runs_certified (run_spec _), hle⟩
  have hdiv2 : (2 * (J x).optCount) / 2 ^ (bPoly.eval x.length + 1) = ustar + 1 := by
    rw [Nat.pow_succ', Nat.mul_div_mul_left _ _ (by omega : 0 < 2)]; exact hdiv
  rw [hdiv2]
  obtain ⟨c, hrun, hhalt, hout⟩ := hM x
  have hrep := BitOracleReplay.guarded_run M L x t c hrun hhalt
  have hy_eq : ystar = characteristic L' x := by
    dsimp [ystar]; change (((replay M x (replies M L x t)).stk M.base.k₁).map M.outputAlphabet).headD false = _
    rw [hrep, hout]; rfl
  have hodd : (ustar + 1) % 2 = 1 ↔ ystar = true := by
    dsimp [ustar]; cases ystar <;> simp; omega
  classical
  rw [hodd, hy_eq, characteristic, decide_eq_true_eq]

private theorem r5_reduce_from_rank {target : List Bool → Prop} {enc : SuccinctTwoProverGame → List Bool}
    (henc : Computes (fun w => match readGame w with | some Γ => enc Γ | none => []))
    (hspec : ∀ Γ j, target (frame (enc Γ) (unary j)) ↔ ((2 * Γ.optCount) / 2 ^ j) % 2 = 1)
    (hMIP : FeigeLovaszMIP₂) {L' : List Bool → Prop} (hL' : InPNEXP₂ L') :
    NondeterministicTime.PolyReduces L' target := by
  obtain ⟨J, bPoly, hJ_comp, hpar⟩ := r5_mix_parity_reduction hMIP hL'
  have hred : Computes (fun x => frame (enc (J x)) (unary (bPoly.eval x.length + 1))) := by
    apply Writes.computes
    have hJg : Writes id (fun x => encodeGame (J x)) := (Writes.input id).map hJ_comp
    have hE : Writes id (fun x => enc (J x)) := (hJg.map henc).eq fun x => by simp [readGame_encode]
    have hidx := ((Writes.input id).length.eval bPoly).add (Counts.constant id 1)
    exact hE.pair hidx.unary
  exact polyReduces_of_computes hred fun x => (hpar x).trans (hspec (J x) (bPoly.eval x.length + 1)).symm

private theorem r5_reduce_from_rank_bin {target : List Bool → Prop} {enc : SuccinctTwoProverGame → List Bool}
    (henc : Computes (fun w => match readGame w with | some Γ => enc Γ | none => []))
    (hspec : ∀ Γ j, target (frame (enc Γ) (encodeNat j)) ↔ ((2 * Γ.optCount) / 2 ^ j) % 2 = 1)
    (hMIP : FeigeLovaszMIP₂) {L' : List Bool → Prop} (hL' : InPNEXP₂ L') :
    NondeterministicTime.PolyReduces L' target := by
  obtain ⟨J, bPoly, hJ_comp, hpar⟩ := r5_mix_parity_reduction hMIP hL'
  have hred : Computes (fun x => frame (enc (J x)) (encodeNat (bPoly.eval x.length + 1))) := by
    apply Writes.computes
    have hJg : Writes id (fun x => encodeGame (J x)) := (Writes.input id).map hJ_comp
    have hE : Writes id (fun x => enc (J x)) := (hJg.map henc).eq fun x => by simp [readGame_encode]
    have hidx := ((Writes.input id).length.eval bPoly).add (Counts.constant id 1)
    exact hE.pair (Writes.encodeNat_of_counts hidx)
  exact polyReduces_of_computes hred fun x => (hpar x).trans (hspec (J x) (bPoly.eval x.length + 1)).symm

/-- Variable-index bit-decision completeness (R5) for `bitA`, `bitR` (and binary-index variants)
under explicit `FeigeLovaszMIP₂`. -/
theorem r5_pnexp_complete (hMIP : FeigeLovaszMIP₂) :
    PNEXP₂Complete bitA ∧ PNEXP₂Complete bitR ∧
    PNEXP₂Complete bitABinary ∧ PNEXP₂Complete bitRBinary := by
  have hm := r5_membership
  have hA_spec : ∀ Γ j, bitA (frame (GlobalRankEncoding.encodeInstance (compileGameToRank Γ 0)) (unary j)) ↔
      ((2 * Γ.optCount) / 2 ^ j) % 2 = 1 := fun Γ j => by
    rw [bitA_iff]
    have heq : exactGlobalRankVal (compileGameToRank Γ 0) = 2 * Γ.optCount :=
      exactRankVal_eq (fun _ _ _ _ _ => trivial) (compileGameToRank_rank Γ 0 Γ.optCount_spec)
    rw [heq]
  have hAb_spec : ∀ Γ j, bitABinary (frame (GlobalRankEncoding.encodeInstance (compileGameToRank Γ 0)) (encodeNat j)) ↔
      ((2 * Γ.optCount) / 2 ^ j) % 2 = 1 := fun Γ j => by
    rw [bitABinary_iff]
    have heq : exactGlobalRankVal (compileGameToRank Γ 0) = 2 * Γ.optCount :=
      exactRankVal_eq (fun _ _ _ _ _ => trivial) (compileGameToRank_rank Γ 0 Γ.optCount_spec)
    rw [heq]
  have htoAct : Computes (fun w => match readGame w with
      | some Γ => ActualRankEncoding.encodeInstance (GlobalRankEncoding.toActual (compileGameToRank Γ 0))
      | none => []) := by
    apply Writes.computes
    have hG := (Writes.input id).map Computes.compileGameToRankBits
    obtain ⟨hok, hq, hsigns, hout, hK⟩ := hG.readGlobalInstance_parts
    let q := fun w => ((GlobalRankEncoding.readInstance (compileGameToRankBits w)).map GlobalRankEncoding.Instance.queries).getD 0
    have hloc : Writes id (fun w => encodeFields (fun i : Fin (q w) => encodeCircuit (BooleanCircuit.constant i.val true))) := by
      have hbody : Writes (rowInput id q) (fun v => encodeCircuit (BooleanCircuit.constant v.2.val true)) :=
        (((Writes.fixed (rowInput id q) [true, false]).append (Counts.column id q).unary).append
          (Writes.fixed (rowInput id q) [false, false, true])).eq (fun _ => rfl)
      exact (Writes.rows hq (fun _ i => encodeCircuit (BooleanCircuit.constant i.val true)) hbody).eq fun _ => rfl
    refine (Writes.branch hok ((((hq.unary.append hsigns).append hloc).append hout).append hK) (Writes.fixed id [])).eq fun w => ?_
    have aux : ∀ o : Option GlobalRankEncoding.Instance,
        (if o.isSome = true then
          unary ((o.map GlobalRankEncoding.Instance.queries).getD 0) ++
            (o.map fun I => encodeSigns I.signs).getD [] ++
            encodeFields (fun i : Fin ((o.map GlobalRankEncoding.Instance.queries).getD 0) =>
              encodeCircuit (BooleanCircuit.constant i.val true)) ++
            (o.map fun I => encodeCircuit I.outputCircuit).getD [] ++
            (o.map fun I => encodeNat I.threshold).getD []
         else []) =
        match o with
        | some I => ActualRankEncoding.encodeInstance (GlobalRankEncoding.toActual I)
        | none => [] := by
      rintro (_ | I) <;> rfl
    refine (aux (GlobalRankEncoding.readInstance (compileGameToRankBits w))).trans ?_
    dsimp only [compileGameToRankBits]
    cases readGame w with
    | none => rfl
    | some Γ => simp [GlobalRankEncoding.readInstance_encode]
  have hR_val : ∀ Γ, exactActualRankVal (GlobalRankEncoding.toActual (compileGameToRank Γ 0)) = 2 * Γ.optCount := by
    intro Γ
    let I := compileGameToRank Γ 0
    have heq : exactActualRankVal (GlobalRankEncoding.toActual I) = exactGlobalRankVal I := by
      unfold exactActualRankVal exactGlobalRankVal
      rw [GlobalRankEncoding.system_top]
      exact dite_eq_left (fun _ _ _ _ _ => trivial)
    rw [heq]
    exact exactRankVal_eq (fun _ _ _ _ _ => trivial) (compileGameToRank_rank Γ 0 Γ.optCount_spec)
  exact ⟨⟨hm.1, fun _ hL' => r5_reduce_from_rank Computes.compileGameToRankBits hA_spec hMIP hL'⟩,
    ⟨hm.2.1, fun _ hL' => r5_reduce_from_rank htoAct (fun Γ j => by rw [bitR_iff, hR_val]) hMIP hL'⟩,
    ⟨hm.2.2.2.1, fun _ hL' => r5_reduce_from_rank_bin Computes.compileGameToRankBits hAb_spec hMIP hL'⟩,
    ⟨hm.2.2.2.2.1, fun _ hL' => r5_reduce_from_rank_bin htoAct (fun Γ j => by rw [bitRBinary_iff, hR_val]) hMIP hL'⟩⟩

theorem r5_pnexp_complete_minRank (hMIP : FeigeLovaszMIP₂) (P : ProbePreservingCompiler) :
    PNEXP₂Complete bitMu ∧ PNEXP₂Complete bitMuBinary := by
  have hm := r5_membership
  exact ⟨⟨hm.2.2.1, fun _ hL' => r5_reduce_from_rank P.computes (fun Γ j => by
      rw [bitMu_iff, exactMinRankVal_unique (P.optRank_eq Γ Γ.optCount Γ.optCount_spec)]) hMIP hL'⟩,
    ⟨hm.2.2.2.2.2, fun _ hL' => r5_reduce_from_rank_bin P.computes (fun Γ j => by
      rw [bitMuBinary_iff, exactMinRankVal_unique (P.optRank_eq Γ Γ.optCount Γ.optCount_spec)]) hMIP hL'⟩⟩

end NPOracle.ReverseGame
