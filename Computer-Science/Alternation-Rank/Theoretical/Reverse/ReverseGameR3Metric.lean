import Theoretical.Reverse.ReverseGameR3Emit
import Theoretical.Rank.RankOracleTime

namespace NPOracle.ReverseGame

open ThresholdEncoding ActualRankEncoding SATQueryCertificate ProjectionBucket BitEmit

/-- Default standalone `GameToRankCompiler` backed by `compileGameToRank`. -/
def gameToRankCompiler_default : GameToRankCompiler where
  compile := compileGameToRank
  rank_eq Γ K _ hM := compileGameToRank_rank Γ K hM
  computes := Computes.compileGameToRankBits

/-- Reusable helper for `Krentel.MetricReduction` whose postprocessor only needs
correctness on inputs of the form `frame w (g (preF w))`. -/
theorem metricReduction_on {f g preF postF : List Bool → List Bool}
    (hpre : Computes preF)
    (hpost : Writes (fun w => frame w (g (preF w))) postF)
    (heq : ∀ w, f w = postF w) : Krentel.MetricReduction f g := by
  obtain ⟨pre, rfl⟩ := hpre
  obtain ⟨post, hp⟩ := hpost
  exact ⟨pre, post, fun w => (heq w).trans (hp w).symm⟩

private def dummyGlobalM : GlobalRankEncoding.Instance :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, BooleanCircuit.constant 0 false, 0⟩

private def dummyActualM : ActualRankEncoding.Instance :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, BooleanCircuit.constant 0 false, 0⟩

private theorem isEmpty_test {A : Type} {s w : A → List Bool} (hw : Writes s w) :
    Tests s (fun a => (w a).isEmpty) :=
  (hw.length.equal (Counts.constant s 0)).same fun a => by cases w a <;> rfl

theorem r3_metric_global_to_alpha : Krentel.MetricReduction exactGlobalRank exactSuccinctAlpha := by
  let S := fun w : List Bool => frame w (exactSuccinctAlpha (compileGlobalBlockGraphBits w))
  have hrf := (Writes.input S).readFrame_parts
  have hw : Writes S id := hrf.2.1.eq fun w => by simp [S, readFrame_encode]
  have hv : Writes S (fun w => exactSuccinctAlpha (compileGlobalBlockGraphBits w)) :=
    hrf.2.2.eq fun w => by simp [S, readFrame_encode]
  obtain ⟨hok, hq, _, hout, _⟩ := hw.readGlobalInstance_parts
  let I : List Bool → GlobalRankEncoding.Instance := fun w => (GlobalRankEncoding.readInstance w).getD dummyGlobalM
  have hqI : Counts S (fun w => (I w).queries) := hq.same fun w => by
    dsimp [I]; cases GlobalRankEncoding.readInstance w <;> rfl
  have hoI : Writes S (fun w => encodeCircuit (I w).outputCircuit) :=
    (Writes.branch hok hout (Writes.fixed S (encodeCircuit dummyGlobalM.outputCircuit))).eq fun w =>
      opt_getD_branch (GlobalRankEncoding.readInstance w) dummyGlobalM (fun g => encodeCircuit g.outputCircuit)
  have hg0 := Tests.evalCircuit hqI hoI ((Writes.zeros hqI).eq (g := fun w => List.ofFn (zeroTranscript (I w).queries)) fun w => by
    apply List.ext_getElem <;> simp [zeroTranscript])
  have hg1 := Tests.evalCircuit hqI hoI (Writes.digits hqI (fun _ _ => true) (Tests.fixed _ true))
  have hδ := hg0.xor hg1
  have hbody := Writes.branch (isEmpty_test hv)
    (Writes.branch hδ (Writes.fixed S [true]) (Writes.fixed S []))
    (hv.append (Writes.branch hδ (Writes.fixed S [true]) (Writes.fixed S [false])))
  refine metricReduction_on Computes.compileGlobalBlockGraphBits
    (Writes.branch hok hbody (Writes.fixed S [])) fun w => ?_
  unfold exactGlobalRank exactSuccinctAlpha compileGlobalBlockGraphBits
  rcases h : GlobalRankEncoding.readInstance w with _ | inst
  · simp [h]
  · simp only [id_eq, h, Option.isSome_some, ↓reduceIte, readGraph_encode]
    have hI : I w = inst := by simp [I, h]
    obtain ⟨α, hα, heq⟩ := compileGlobalBlockGraph_rank inst (exactGlobalRankVal_spec inst)
    have hαeq : (compileGlobalBlockGraph inst).alpha = α :=
      (compileGlobalBlockGraph inst).alpha_unique (compileGlobalBlockGraph inst).alpha_spec hα
    rw [hαeq, heq]
    let d : Bool := Bool.xor (inst.outputCircuit.eval (zeroTranscript inst.queries))
      (inst.outputCircuit.eval (fun _ => true))
    have hd : (if inst.outputCircuit.eval (zeroTranscript inst.queries) =
        inst.outputCircuit.eval (fun _ => true) then 0 else 1) = if d then 1 else 0 := by
      exact (show ∀ b1 b2 : Bool, (if b1 = b2 then 0 else 1) = if (b1 ^^ b2) = true then 1 else 0 from by decide) _ _
    rw [hd, encodeNat_double_add]
    have hx : Bool.xor ((I w).outputCircuit.eval (zeroTranscript (I w).queries))
        ((I w).outputCircuit.eval (fun _ => true)) = d := by rw [hI]
    simp only [hx]; cases (encodeNat α).isEmpty <;> cases d <;> rfl

theorem r3_metric_alpha_to_total : Krentel.MetricReduction exactSuccinctAlpha exactTotalAlpha := by
  let S := fun w : List Bool => frame w (exactTotalAlpha (totalizeBits w))
  have hrf := (Writes.input S).readFrame_parts
  have hw : Writes S id := hrf.2.1.eq fun w => by simp [S, readFrame_encode]
  have hv : Writes S (fun w => exactTotalAlpha (totalizeBits w)) :=
    hrf.2.2.eq fun w => by simp [S, readFrame_encode]
  obtain ⟨hok, _, _, _⟩ := hw.readGraph_parts
  have hwid : Counts S (fun w => (exactTotalAlpha (totalizeBits w)).length + 1) :=
    hv.length.add (Counts.constant S 1)
  have hval := Writes.lowBits_resize hwid hv.lowBits_of_bigEndian fun w => by
    unfold readNat; exact binary_bound _
  have hone : Writes S (fun w => lowBits ((exactTotalAlpha (totalizeBits w)).length + 1)
      (if (readGraph w).isSome then 1 else 0)) :=
    (Writes.branch hok (two_pow_writer hwid (Counts.constant S 0)) (zero_writer hwid)).eq fun w => by
      dsimp only [id_eq]; by_cases hc : (readGraph w).isSome = true <;> simp [hc]
  have hsub := Writes.encodeNat_of_lowBits
    (Writes.lowBits_sub hwid hval hone
      (fun w => by
        cases h : readGraph w with
        | none => simp
        | some G =>
          simp only [Option.isSome_some, ↓reduceIte, exactTotalAlpha, totalizeBits, h, readTotalGraph_encode]
          rw [readNat_encode]
          have ht := (totalize_alpha_iff G G.alpha).mp G.alpha_spec
          have heq := (totalize G).alpha_unique (totalize G).alpha_spec ht
          omega)
      (fun w => by
        have hb : readNat (exactTotalAlpha (totalizeBits w)) < 2 ^ (exactTotalAlpha (totalizeBits w)).length := by
          unfold readNat; exact binary_bound _
        exact hb.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))))
    (fun w => by
      have hb : readNat (exactTotalAlpha (totalizeBits w)) < 2 ^ (exactTotalAlpha (totalizeBits w)).length := by
        unfold readNat; exact binary_bound _
      exact (Nat.sub_le _ _).trans_lt (hb.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))))
  refine metricReduction_on Computes.totalizeBits (Writes.branch hok hsub (Writes.fixed S [])) fun w => ?_
  unfold exactSuccinctAlpha exactTotalAlpha totalizeBits
  cases h : readGraph w with
  | none => simp [id_eq, h]
  | some G =>
    simp only [id_eq, h, Option.isSome_some, ↓reduceIte, readTotalGraph_encode, readNat_encode]
    have ht := (totalize_alpha_iff G G.alpha).mp G.alpha_spec
    have heq := (totalize G).alpha_unique (totalize G).alpha_spec ht
    rw [heq, Nat.add_sub_cancel]

private theorem total_toSuccinct_alpha (G : TotalSuccinctGraph) :
    G.toSuccinct.IsAlpha G.alpha := by
  have hind : ∀ S, G.toSuccinct.IsIndepSet S ↔ G.IsIndepSet S := fun S => by
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨fun u _ => BooleanCircuit.eval_constant u true, h⟩
  obtain ⟨⟨S, hS, hSc⟩, hmax⟩ := G.alpha_spec
  exact ⟨⟨S, (hind S).mpr hS, hSc⟩, fun T hT => hmax T ((hind T).mp hT)⟩

theorem r3_metric_total_to_game : Krentel.MetricReduction exactTotalAlpha exactGameCount := by
  let preF : List Bool → List Bool := fun w =>
    match readTotalGraph w with
    | some G => encodeGame (compileConflictGame G.toSuccinct G.addrBits)
    | none => []
  have hpre : Computes preF := by
    apply Writes.computes
    obtain ⟨hok, hb, he⟩ := (Writes.input id).readTotalGraph_parts
    let constTrue : Writes id (fun w => encodeCircuit (BooleanCircuit.constant
        ((Option.map TotalSuccinctGraph.addrBits (readTotalGraph w)).getD 0) true)) :=
      (((Writes.fixed id [true, false]).append hb.unary).append (Writes.fixed id [false, false, true])).eq fun w => rfl
    let encG := hb.unary.append (constTrue.pair he)
    let raw := (hb.unary.append encG).map Computes.compileConflictGameBits
    refine (Writes.branch hok raw (Writes.fixed id [])).eq fun w => ?_
    dsimp only [preF, id_eq]
    have aux : ∀ o : Option TotalSuccinctGraph,
        (if o.isSome = true then
          compileConflictGameBits (unary ((o.map TotalSuccinctGraph.addrBits).getD 0) ++
            (unary ((o.map TotalSuccinctGraph.addrBits).getD 0) ++
              frame (encodeCircuit (BooleanCircuit.constant ((o.map TotalSuccinctGraph.addrBits).getD 0) true))
                ((o.map fun G => encodeCircuit G.edge).getD [])))
        else []) =
        match o with
        | some G => encodeGame (compileConflictGame G.toSuccinct G.addrBits)
        | none => [] := by
      rintro (_ | G)
      · rfl
      · simp only [Option.isSome_some, Option.map_some, Option.getD_some, ite_true]
        have hge : unary G.addrBits ++ frame (encodeCircuit (BooleanCircuit.constant G.addrBits true)) (encodeCircuit G.edge) =
            encodeGraph G.toSuccinct := rfl
        rw [hge]; simp [compileConflictGameBits, readUnary_encode, readGraph_encode]
    exact aux (readTotalGraph w)
  let S := fun w : List Bool => frame w (exactGameCount (preF w))
  have hrf := (Writes.input S).readFrame_parts
  have hw : Writes S id := hrf.2.1.eq fun w => by simp [S, readFrame_encode]
  have hv : Writes S (fun w => exactGameCount (preF w)) := hrf.2.2.eq fun w => by simp [S, readFrame_encode]
  obtain ⟨hok, hb, _⟩ := hw.readTotalGraph_parts
  let b := fun w => ((readTotalGraph w).map TotalSuccinctGraph.addrBits).getD 0
  let wid := fun w => 2 * b w + (exactGameCount (preF w)).length + 1
  have h2b := (Counts.constant S 2).mul hb
  have hwid : Counts S wid := (h2b.add hv.length).add (Counts.constant S 1)
  have hval := Writes.lowBits_resize hwid hv.lowBits_of_bigEndian fun w => by
    unfold readNat; exact binary_bound _
  have hp2 := two_pow_writer hwid h2b
  have hp1 := two_pow_writer hwid hb
  have hoff := Writes.lowBits_sub hwid hp2 hp1
    (fun w => Nat.pow_le_pow_right (by omega) (by dsimp [b]; omega))
    (fun w => Nat.pow_lt_pow_right (by omega) (by dsimp [wid, b]; omega))
  have hoff' : Writes S (fun w => lowBits (wid w) (if (readTotalGraph w).isSome then 2 ^ (2 * b w) - 2 ^ b w else 0)) :=
    (Writes.branch hok hoff (zero_writer hwid)).eq fun w => by
      dsimp only [id_eq, b, wid]; by_cases hc : (readTotalGraph w).isSome = true <;> simp [hc]
  have hsub := Writes.encodeNat_of_lowBits
    (Writes.lowBits_sub hwid hval hoff'
      (fun w => by
        cases h : readTotalGraph w with
        | none => simp
        | some G =>
          simp only [Option.isSome_some, ↓reduceIte, exactGameCount, preF, h, readGame_encode, readNat_encode, b, Option.map_some, Option.getD_some]
          have hopt := compileConflictGame_optimal G.toSuccinct G.addrBits (total_toSuccinct_alpha G)
          have hle : G.alpha ≤ 2 ^ G.addrBits := G.toSuccinct.alpha_le_two_pow (total_toSuccinct_alpha G)
          rw [Nat.min_eq_right hle] at hopt
          have heq := (compileConflictGame G.toSuccinct G.addrBits).optCount_unique
            (compileConflictGame G.toSuccinct G.addrBits).optCount_spec hopt
          have hsq : 2 ^ (2 * G.addrBits) - 2 ^ G.addrBits = 2 ^ G.addrBits * (2 ^ G.addrBits - 1) := by
            rw [Nat.two_mul, Nat.pow_add, Nat.mul_sub, Nat.mul_one]
          rw [heq, hsq]; exact Nat.le_add_right _ _)
      (fun w => by
        have hb0 : readNat (exactGameCount (preF w)) < 2 ^ (exactGameCount (preF w)).length := by
          unfold readNat; exact binary_bound _
        exact hb0.trans_le (Nat.pow_le_pow_right (by omega) (by dsimp [wid]; omega))))
    (fun w => by
      have hb0 : readNat (exactGameCount (preF w)) < 2 ^ (exactGameCount (preF w)).length := by
        unfold readNat; exact binary_bound _
      exact (Nat.sub_le _ _).trans_lt (hb0.trans_le (Nat.pow_le_pow_right (by omega) (by dsimp [wid]; omega))))
  refine metricReduction_on hpre (Writes.branch hok hsub (Writes.fixed S [])) fun w => ?_
  unfold exactTotalAlpha exactGameCount
  cases h : readTotalGraph w with
  | none => simp [id_eq, h]
  | some G =>
    simp only [id_eq, h, Option.isSome_some, ↓reduceIte, preF, readGame_encode, readNat_encode, b, Option.map_some, Option.getD_some]
    have hopt := compileConflictGame_optimal G.toSuccinct G.addrBits (total_toSuccinct_alpha G)
    have hle : G.alpha ≤ 2 ^ G.addrBits := G.toSuccinct.alpha_le_two_pow (total_toSuccinct_alpha G)
    rw [Nat.min_eq_right hle] at hopt
    have heq := (compileConflictGame G.toSuccinct G.addrBits).optCount_unique
      (compileConflictGame G.toSuccinct G.addrBits).optCount_spec hopt
    have hsq : 2 ^ (2 * G.addrBits) - 2 ^ G.addrBits = 2 ^ G.addrBits * (2 ^ G.addrBits - 1) := by
      rw [Nat.two_mul, Nat.pow_add, Nat.mul_sub, Nat.mul_one]
    rw [heq, hsq, Nat.add_sub_cancel_left]

theorem r3_metric_game_to_global : Krentel.MetricReduction exactGameCount exactGlobalRank := by
  let S := fun w : List Bool => frame w (exactGlobalRank (compileGameToRankBits w))
  have hv : Writes S (fun w => exactGlobalRank (compileGameToRankBits w)) :=
    (Writes.input S).readFrame_parts.2.2.eq fun w => by simp [S, readFrame_encode]
  refine metricReduction_on Computes.compileGameToRankBits
    (hv.shiftRightBits (Counts.constant S 1)).stripLeadingFalse fun w => ?_
  rw [stripLeadingFalse_readNat, readNat_shiftRightBits]
  unfold exactGameCount exactGlobalRank compileGameToRankBits
  cases h : readGame w with
  | none =>
    have hr : GlobalRankEncoding.readInstance [] = none := rfl
    rw [hr]; exact encodeNat_zero_eq.symm
  | some Γ =>
    simp only [GlobalRankEncoding.readInstance_encode, readNat_encode]
    have hr := compileGameToRank_rank Γ 0 Γ.optCount_spec
    have heq : exactGlobalRankVal (compileGameToRank Γ 0) = 2 * Γ.optCount :=
      exactRankVal_eq (fun _ _ _ _ _ => trivial) hr
    rw [heq]; simp

theorem r3_metric_global_to_actual : Krentel.MetricReduction exactGlobalRank exactActualRank := by
  let preF : List Bool → List Bool := fun w =>
    match GlobalRankEncoding.readInstance w with
    | some I => ActualRankEncoding.encodeInstance (GlobalRankEncoding.toActual I)
    | none => []
  have hpre : Computes preF := by
    apply Writes.computes
    obtain ⟨hok, hq, hG, hout, hK⟩ := (Writes.input id).readGlobalInstance_parts
    let q := fun w => ((GlobalRankEncoding.readInstance w).map GlobalRankEncoding.Instance.queries).getD 0
    have hloc : Writes id (fun w => encodeFields (fun i : Fin (q w) => encodeCircuit (BooleanCircuit.constant i.val true))) :=
      (Writes.rows hq (fun _ i => encodeCircuit (BooleanCircuit.constant i.val true))
        (((Writes.fixed _ [true, false]).append (Counts.column id q).unary).append
          (Writes.fixed _ [false, false, true]) |>.eq fun _ => rfl)).eq fun _ => rfl
    have hbody := (((hq.unary.append hG).append hloc).append hout).append hK
    refine (Writes.branch hok hbody (Writes.fixed id [])).eq fun w => ?_
    dsimp only [preF, id_eq, q]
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
    exact aux (GlobalRankEncoding.readInstance w)
  let S := fun w : List Bool => frame w (exactActualRank (preF w))
  refine metricReduction_on hpre ((Writes.input S).readFrame_parts.2.2.eq (g := fun w => exactActualRank (preF w)) fun w => by simp [S, readFrame_encode]) fun w => ?_
  unfold exactGlobalRank exactActualRank; dsimp only [preF]
  cases h : GlobalRankEncoding.readInstance w with
  | none => rfl
  | some I =>
    simp only [ActualRankEncoding.readInstance_encode]
    congr 1; unfold exactActualRankVal exactGlobalRankVal
    rw [GlobalRankEncoding.system_top]
    have hres : Respects I.signs.graph (topSystem I.queries) := fun _ _ _ _ _ => trivial
    exact (ite_eq_left hres).symm

theorem globalRankBits_eq_pad (w : List Bool) :
    match GlobalRankEncoding.readInstance w with
    | none => BitOracleTime.globalRankBits w = [] ∧ exactGlobalRank w = []
    | some I =>
      readNat (BitOracleTime.globalRankBits w) = exactGlobalRankVal I ∧
      (BitOracleTime.globalRankBits w).length = I.queries ∧
      (exactGlobalRank w).length ≤ I.queries := by
  unfold BitOracleTime.globalRankBits exactGlobalRank
  cases h : GlobalRankEncoding.readInstance w with
  | none => simp
  | some I =>
    simp only [Option.map_some, Option.getD_some, List.length_ofFn, readNat_ofFn, binaryValue_encode]
    have hsp := GlobalRankEncoding.exactValueProgram_spec h
    have heq' : (GlobalRankEncoding.exactValueProgram w).eval
        (BitOracleTime.characteristic GlobalRankEncoding.Language) = exactGlobalRankVal I :=
      (exactRankVal_eq (fun _ _ _ _ _ => trivial) hsp.1).symm
    have hlt : exactGlobalRankVal I < 2 ^ I.queries := by rw [← heq']; exact Nat.size_le.mp hsp.2.1
    refine ⟨?_, ?_, ?_⟩
    ·
      rw [heq', Nat.mod_eq_of_lt hlt]
    · trivial
    · rw [encodeNat_length]; exact Nat.size_le.mpr hlt

theorem actualRankBits_eq_pad (w : List Bool) :
    match ActualRankEncoding.readInstance w with
    | none => BitOracleTime.actualRankBits w = [] ∧ exactActualRank w = []
    | some I =>
      readNat (BitOracleTime.actualRankBits w) = exactActualRankVal I ∧
      (BitOracleTime.actualRankBits w).length = I.queries ∧
      (exactActualRank w).length ≤ I.queries := by
  unfold BitOracleTime.actualRankBits exactActualRank
  cases h : ActualRankEncoding.readInstance w with
  | none => simp
  | some I =>
    simp only [Option.map_some, Option.getD_some, List.length_ofFn, readNat_ofFn, binaryValue_encode]
    have hsp := ActualRankEncoding.exactValueProgram_spec h
    have heq : (ActualRankEncoding.exactValueProgram w).eval (BitOracleTime.characteristic ActualRankEncoding.Language) =
        exactActualRankVal I := by
      unfold exactActualRankVal
      by_cases hr : Respects I.signs.graph I.system
      · rw [ite_eq_left hr]; exact (exactRankVal_eq hr (hsp.1 hr)).symm
      · rw [ite_eq_right hr]; exact hsp.2.1 hr
    have hsz : (exactActualRankVal I).size ≤ I.queries := heq ▸ hsp.2.2.1
    rw [heq, Nat.mod_eq_of_lt (Nat.size_le.mp hsz), encodeNat_length]
    exact ⟨rfl, trivial, hsz⟩

theorem r3_metric_global_to_bits : Krentel.MetricReduction exactGlobalRank BitOracleTime.globalRankBits := by
  let S := fun w : List Bool => frame w (BitOracleTime.globalRankBits w)
  have hv : Writes S (fun w => BitOracleTime.globalRankBits w) :=
    (Writes.input S).readFrame_parts.2.2.eq fun w => by simp [S, readFrame_encode]
  refine metricReduction_on BitEmit.self hv.stripLeadingFalse fun w => ?_
  rw [stripLeadingFalse_readNat]
  have h := globalRankBits_eq_pad w
  cases hr : GlobalRankEncoding.readInstance w with
  | none => rw [hr] at h; rw [h.1, h.2]; exact encodeNat_zero_eq.symm
  | some I => rw [hr] at h; rw [h.1]; unfold exactGlobalRank; simp [hr]

theorem r3_metric_bits_to_global : Krentel.MetricReduction BitOracleTime.globalRankBits exactGlobalRank := by
  let S := fun w : List Bool => frame w (exactGlobalRank w)
  have hrf := (Writes.input S).readFrame_parts
  have hw : Writes S id := hrf.2.1.eq fun w => by simp [S, readFrame_encode]
  have hv : Writes S (fun w => exactGlobalRank w) := hrf.2.2.eq fun w => by simp [S, readFrame_encode]
  have hq := hw.readGlobalInstance_parts.2.1
  refine metricReduction_on BitEmit.self ((Writes.zeros (hq.sub hv.length)).append hv) fun w => ?_
  have h := globalRankBits_eq_pad w
  cases hr : GlobalRankEncoding.readInstance w with
  | none => rw [hr] at h; simp [id_eq, hr, h.1, h.2]
  | some I =>
    rw [hr] at h; simp only [id_eq, hr, Option.map_some, Option.getD_some]
    unfold exactGlobalRank at h ⊢; simp only [hr] at h ⊢
    have hsz : (encodeNat (exactGlobalRankVal I)).length ≤ I.queries := h.2.2
    let pad := List.replicate (I.queries - (encodeNat (exactGlobalRankVal I)).length) false ++
      encodeNat (exactGlobalRankVal I)
    have hlen : pad.length = I.queries := by
      simp only [pad, List.length_append, List.length_replicate]; omega
    have hrn : readNat pad = exactGlobalRankVal I := by
      dsimp only [pad]; rw [readNat_append, readNat_encode]
      have hz2 : ∀ m, readNat (List.replicate m false) = 0 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [List.replicate_succ', readNat_append, ih]; rfl
      rw [hz2]; simp
    have hrt : ∀ l : List Bool, List.ofFn (binaryTranscript l.length (readNat l)) = l := fun l => by
      unfold readNat; rw [encode_binaryValue, List.ofFn_get]
    have e2 : List.ofFn (binaryTranscript I.queries (exactGlobalRankVal I)) = BitOracleTime.globalRankBits w := by
      have h' := hrt (BitOracleTime.globalRankBits w); rwa [h.2.1, h.1] at h'
    have e3 : List.ofFn (binaryTranscript I.queries (exactGlobalRankVal I)) = pad := by
      have h' := hrt pad; rwa [hlen, hrn] at h'
    exact e2.symm.trans e3

theorem r3_metric_actual_to_bits : Krentel.MetricReduction exactActualRank BitOracleTime.actualRankBits := by
  let S := fun w : List Bool => frame w (BitOracleTime.actualRankBits w)
  have hv : Writes S (fun w => BitOracleTime.actualRankBits w) :=
    (Writes.input S).readFrame_parts.2.2.eq fun w => by simp [S, readFrame_encode]
  refine metricReduction_on BitEmit.self hv.stripLeadingFalse fun w => ?_
  rw [stripLeadingFalse_readNat]
  have h := actualRankBits_eq_pad w
  cases hr : ActualRankEncoding.readInstance w with
  | none => rw [hr] at h; rw [h.1, h.2]; exact encodeNat_zero_eq.symm
  | some I => rw [hr] at h; rw [h.1]; unfold exactActualRank; simp [hr]

theorem r3_metric_bits_to_actual : Krentel.MetricReduction BitOracleTime.actualRankBits exactActualRank := by
  let S := fun w : List Bool => frame w (exactActualRank w)
  have hrf := (Writes.input S).readFrame_parts
  have hw : Writes S id := hrf.2.1.eq fun w => by simp [S, readFrame_encode]
  have hv : Writes S (fun w => exactActualRank w) := hrf.2.2.eq fun w => by simp [S, readFrame_encode]
  have hq := hw.readActualInstance_parts.2.1
  refine metricReduction_on BitEmit.self ((Writes.zeros (hq.sub hv.length)).append hv) fun w => ?_
  have h := actualRankBits_eq_pad w
  cases hr : ActualRankEncoding.readInstance w with
  | none => rw [hr] at h; simp [id_eq, hr, h.1, h.2]
  | some I =>
    rw [hr] at h; simp only [id_eq, hr, Option.map_some, Option.getD_some]
    unfold exactActualRank at h ⊢; simp only [hr] at h ⊢
    have hsz : (encodeNat (exactActualRankVal I)).length ≤ I.queries := h.2.2
    let pad := List.replicate (I.queries - (encodeNat (exactActualRankVal I)).length) false ++
      encodeNat (exactActualRankVal I)
    have hlen : pad.length = I.queries := by
      simp only [pad, List.length_append, List.length_replicate]; omega
    have hrn : readNat pad = exactActualRankVal I := by
      dsimp only [pad]; rw [readNat_append, readNat_encode]
      have hz2 : ∀ m, readNat (List.replicate m false) = 0 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [List.replicate_succ', readNat_append, ih]; rfl
      rw [hz2]; simp
    have hrt : ∀ l : List Bool, List.ofFn (binaryTranscript l.length (readNat l)) = l := fun l => by
      unfold readNat; rw [encode_binaryValue, List.ofFn_get]
    have e2 : List.ofFn (binaryTranscript I.queries (exactActualRankVal I)) = BitOracleTime.actualRankBits w := by
      have h' := hrt (BitOracleTime.actualRankBits w); rwa [h.2.1, h.1] at h'
    have e3 : List.ofFn (binaryTranscript I.queries (exactActualRankVal I)) = pad := by
      have h' := hrt pad; rwa [hlen, hrn] at h'
    exact e2.symm.trans e3

theorem r3_metric_actual_to_alpha_valid :
    ∃ pre post : Generator, ∀ I : ActualRankEncoding.Instance,
      Respects I.signs.graph I.system →
        exactActualRank (ActualRankEncoding.encodeInstance I) =
          post.generate (frame (ActualRankEncoding.encodeInstance I)
            (exactSuccinctAlpha (pre.generate (ActualRankEncoding.encodeInstance I)))) := by
  obtain ⟨pre, hpre⟩ := Computes.compileActualBlockGraphBits
  let S := fun I : ActualRankEncoding.Instance =>
    frame (ActualRankEncoding.encodeInstance I)
      (exactSuccinctAlpha (pre.generate (ActualRankEncoding.encodeInstance I)))
  have hrf := (Writes.input S).readFrame_parts
  have hw : Writes S (fun I => ActualRankEncoding.encodeInstance I) :=
    hrf.2.1.eq fun I => by simp [S, readFrame_encode]
  have hv : Writes S (fun I => exactSuccinctAlpha (pre.generate (ActualRankEncoding.encodeInstance I))) :=
    hrf.2.2.eq fun I => by simp [S, readFrame_encode]
  obtain ⟨_, hq, _, hloc, hout, _⟩ := hw.readActualInstance_parts
  have hqI : Counts S (fun I => I.queries) := hq.same fun I => by simp [ActualRankEncoding.readInstance_encode]
  have hlI : Writes S (fun I => BitEmit.table (List.ofFn fun i => encodeCircuit (I.localCircuit i))) :=
    hloc.eq fun I => by
      have aux : ∀ (o : Option ActualRankEncoding.Instance), o = some I →
          (o.map fun J => BitEmit.table (List.ofFn fun i => encodeCircuit (J.localCircuit i))).getD [] =
          BitEmit.table (List.ofFn fun i => encodeCircuit (I.localCircuit i)) := by rintro _ rfl; rfl
      exact aux _ (ActualRankEncoding.readInstance_encode I)
  have hoI : Writes S (fun I => encodeCircuit I.outputCircuit) :=
    hout.eq fun I => by
      have aux : ∀ (o : Option ActualRankEncoding.Instance), o = some I →
          (o.map fun J => encodeCircuit J.outputCircuit).getD [] = encodeCircuit I.outputCircuit := by rintro _ rfl; rfl
      exact aux _ (ActualRankEncoding.readInstance_encode I)
  have hrun := Writes.evalRun hqI hlI
  have hg0 := Tests.evalCircuit hqI hoI ((Writes.zeros hqI).eq (g := fun I => List.ofFn (zeroTranscript I.queries)) fun _ => by
    apply List.ext_getElem <;> simp [zeroTranscript])
  have hgr := Tests.evalCircuit hqI hoI hrun
  have hδ := hg0.xor hgr
  obtain ⟨post, hpost⟩ := Writes.branch (isEmpty_test hv)
    (Writes.branch hδ (Writes.fixed S [true]) (Writes.fixed S []))
    (hv.append (Writes.branch hδ (Writes.fixed S [true]) (Writes.fixed S [false])))
  refine ⟨pre, post, fun I hres => ?_⟩
  rw [hpost I]
  have hp : pre.generate (ActualRankEncoding.encodeInstance I) = encodeGraph (compileActualBlockGraph I) := by
    rw [hpre]; simp [compileActualBlockGraphBits, ActualRankEncoding.readInstance_encode]
  simp only [exactActualRank, exactSuccinctAlpha, ActualRankEncoding.readInstance_encode, hp, readGraph_encode]
  obtain ⟨α, hα, heq⟩ := compileActualBlockGraph_rank I hres (exactActualRankVal_spec I hres)
  have hαeq := (compileActualBlockGraph I).alpha_unique (compileActualBlockGraph I).alpha_spec hα
  rw [hαeq, heq]
  rw [show (if I.outputCircuit.eval (zeroTranscript I.queries) = I.outputCircuit.eval (run I.system) then 0 else 1) =
      if Bool.xor (I.outputCircuit.eval (zeroTranscript I.queries)) (I.outputCircuit.eval (run I.system)) then 1 else 0 from by
    cases I.outputCircuit.eval (zeroTranscript I.queries) <;> cases I.outputCircuit.eval (run I.system) <;> rfl]
  rw [encodeNat_double_add]
  cases Bool.xor (I.outputCircuit.eval (zeroTranscript I.queries)) (I.outputCircuit.eval (run I.system)) <;>
    cases (encodeNat α).isEmpty <;> rfl

/-- Full cycle of pairwise metric equivalence among `exactGlobalRank`, `exactSuccinctAlpha`,
`exactTotalAlpha`, and `exactGameCount`. -/
theorem r3_metric_equivalence :
    Krentel.MetricReduction exactGlobalRank exactSuccinctAlpha ∧
    Krentel.MetricReduction exactSuccinctAlpha exactGlobalRank ∧
    Krentel.MetricReduction exactSuccinctAlpha exactTotalAlpha ∧
    Krentel.MetricReduction exactTotalAlpha exactSuccinctAlpha ∧
    Krentel.MetricReduction exactTotalAlpha exactGameCount ∧
    Krentel.MetricReduction exactGameCount exactTotalAlpha ∧
    Krentel.MetricReduction exactGameCount exactGlobalRank ∧
    Krentel.MetricReduction exactGlobalRank exactGameCount ∧
    Krentel.MetricReduction exactGlobalRank exactTotalAlpha ∧
    Krentel.MetricReduction exactTotalAlpha exactGlobalRank ∧
    Krentel.MetricReduction exactSuccinctAlpha exactGameCount ∧
    Krentel.MetricReduction exactGameCount exactSuccinctAlpha := by
  have g_a := r3_metric_global_to_alpha
  have a_t := r3_metric_alpha_to_total
  have t_m := r3_metric_total_to_game
  have m_g := r3_metric_game_to_global
  exact ⟨g_a, metricReduction_trans a_t (metricReduction_trans t_m m_g),
    a_t, metricReduction_trans t_m (metricReduction_trans m_g g_a),
    t_m, metricReduction_trans m_g (metricReduction_trans g_a a_t),
    m_g, metricReduction_trans g_a (metricReduction_trans a_t t_m),
    metricReduction_trans g_a a_t, metricReduction_trans t_m m_g,
    metricReduction_trans a_t t_m, metricReduction_trans m_g g_a⟩

end NPOracle.ReverseGame
