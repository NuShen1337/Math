import Theoretical.Reverse.ReverseGameMinRank
import Theoretical.Rank.RankOracleTime

namespace NPOracle.ReverseGame

open Turing StateTransition Polynomial ThresholdEncoding ActualRankEncoding
  SATQueryCertificate ProjectionBucket BitEmit

/-! ### Optimal certified rank (`μ`) specifications, `MinRankHigh ∈ NEXP₂`, and binary search -/

theorem exactMinRankVal_spec (I : ActualRankEncoding.Instance) :
    IsOptimalCertifiedRank I.system I.outputCircuit.eval (exactMinRankVal I) := by
  unfold exactMinRankVal
  let := Classical.propDecidable
  have hex := optimal_certified_rank_exists I.system I.outputCircuit.eval
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem exactMinRankVal_unique {I : ActualRankEncoding.Instance} {k : Nat}
    (hk : IsOptimalCertifiedRank I.system I.outputCircuit.eval k) :
    exactMinRankVal I = k :=
  optimal_certified_rank_unique (exactMinRankVal_spec I) hk

theorem exactMinRankVal_lt_two_pow (I : ActualRankEncoding.Instance) :
    exactMinRankVal I < 2 ^ I.queries := by
  obtain ⟨G, _, hr⟩ := (exactMinRankVal_spec I).1
  exact rank_bound completion_respects hr.1

theorem minRankHigh_iff (I : ActualRankEncoding.Instance) :
    MinRankHigh (encodeInstance I) ↔ I.threshold ≤ exactMinRankVal I := by
  have hsp := exactMinRankVal_spec I
  constructor
  · rintro ⟨J, hJ, hall⟩
    rw [ActualRankEncoding.readInstance_encode, Option.some.injEq] at hJ; subst hJ
    obtain ⟨G, hv, hr⟩ := hsp.1
    exact hr.2 I.threshold (hall G hv)
  · intro hle
    refine ⟨I, ActualRankEncoding.readInstance_encode I, fun G hv => ?_⟩
    obtain ⟨l, hl⟩ := rank_exists G I.outputCircuit.eval (Completion G I.system) completion_respects
    have hkl : I.threshold ≤ l := hle.trans (hsp.2 G l hv hl)
    obtain ⟨F, v, h0, ha, hc, hf⟩ := hl.1
    exact ⟨fun i => F (i.castLE (Nat.add_le_add_right hkl 1)),
      fun i => v (i.castLE (Nat.add_le_add_right hkl 1)), h0,
      fun i => ha (i.castLE hkl), fun a b hab => hc _ _ (by exact hab), fun a => hf _⟩

theorem table_length_le (xs : List (List Bool)) (B : Nat) (h : ∀ y ∈ xs, y.length ≤ B) :
    (BitEmit.table xs).length ≤ xs.length * (2 * B + 1) := by
  induction xs with
  | nil => simp [BitEmit.table]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [BitEmit.table, List.flatMap_cons, List.length_append, frame, unary_length,
      List.length_nil, List.length_cons, Nat.add_mul, Nat.one_mul] at ht ⊢
    omega

theorem list_ofFn_binaryTranscript_readNat (l : List Bool) :
    List.ofFn (binaryTranscript l.length (readNat l)) = l := by
  unfold readNat; rw [encode_binaryValue, List.ofFn_get]

theorem writes_binaryTranscript {A : Type} {s : A → List Bool} {w cap v : A → Nat}
    (hw : Counts s w) (hcap : Counts s cap) (hv : Counts s v) (hlt : ∀ a, v a ≤ cap a) :
    Writes s (fun a => List.ofFn (binaryTranscript (w a) (v a))) := by
  have h1 := Writes.lowBits_resize hw (lowBits_of_counts hcap hv)
    (fun a => (hlt a).trans_lt Nat.lt_two_pow_self)
  exact (h1.map BitEmit.reverse).eq fun a => by
    rw [← NegativeSharp.bits, List.reverse_reverse]

private def dummyActualM : ActualRankEncoding.Instance :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, BooleanCircuit.constant 0 false, 0⟩

private def certBeforeBool (I : ActualRankEncoding.Instance) (v : Transcript I.queries) (k : Nat) : Bool :=
  (List.finRange k).all fun j =>
    if h : j.val < I.queries then !(v ⟨j.val, h⟩) || (I.localCircuit ⟨j.val, h⟩).eval (history v ⟨j.val, h⟩)
    else true

private theorem certBeforeBool_iff (I : ActualRankEncoding.Instance) (v : Transcript I.queries) (k : Nat) :
    certBeforeBool I v k = true ↔ CertifiedBefore I.system v k := by
  simp only [certBeforeBool, List.all_eq_true, List.mem_finRange, true_implies, CertifiedBefore, Instance.system]
  constructor
  · intro h j hj hv
    have h' := h ⟨j.val, hj⟩
    simp only [j.isLt, dite_true, Fin.eta, hv, Bool.not_true, Bool.false_or] at h'
    exact h'
  · intro h j
    by_cases hj : j.val < I.queries
    · simp only [hj, dite_true, Bool.or_eq_true, Bool.not_eq_true']
      cases hv : v ⟨j.val, hj⟩
      · exact .inl rfl
      · exact .inr (h ⟨j.val, hj⟩ j.isLt hv)
    · simp [hj]

private def relValidBool (I : ActualRankEncoding.Instance) (G : CertificateVerifier.Signs I.queries)
    (T1 : Nat) : Bool :=
  (List.finRange I.queries).all fun i =>
    (List.finRange T1).all fun a =>
      (List.finRange T1).all fun b =>
        let vx := binaryTranscript I.queries a.val
        let vy := binaryTranscript I.queries b.val
        !certBeforeBool I vx i.val || !certBeforeBool I vy i.val ||
          !CertificateVerifier.localTest G i (history vx i) (history vy i) ||
          !(I.localCircuit i).eval (history vx i) || (I.localCircuit i).eval (history vy i)

private theorem relValidBool_iff (I : ActualRankEncoding.Instance) (G : CertificateVerifier.Signs I.queries) :
    relValidBool I G (2 ^ I.queries) = true ↔ RelativeValid G.graph I.system := by
  simp only [relValidBool, List.all_eq_true, List.mem_finRange, true_implies, RelativeValid, Instance.system]
  have imp5 : ∀ (p q r s t : Bool),
      (!p || !q || !r || !s || t) = true ↔ (p = true → q = true → r = true → s = true → t = true) := by
    decide
  constructor
  · intro h i x y hcx hcy hloc hfx
    have h' := (imp5 ..).mp (h i ⟨binaryValue x, binary_bound x⟩ ⟨binaryValue y, binary_bound y⟩)
    rw [encode_binaryValue x, encode_binaryValue y] at h'
    exact h' ((certBeforeBool_iff I x i.val).mpr hcx) ((certBeforeBool_iff I y i.val).mpr hcy)
      ((CertificateVerifier.local_correct G i _ _).mpr hloc) hfx
  · intro h i a b
    refine (imp5 ..).mpr fun hcx hcy hloc hfx => ?_
    exact h i _ _ ((certBeforeBool_iff I _ _).mp hcx) ((certBeforeBool_iff I _ _).mp hcy)
      ((CertificateVerifier.local_correct G i _ _).mp hloc) hfx

private theorem tests_certBefore {A : Type} {s : A → List Bool}
    {I : A → ActualRankEncoding.Instance} {v : ∀ a, Transcript (I a).queries} {k : A → Nat}
    (hk_le : ∀ a, k a ≤ (I a).queries)
    (hI_q : Counts s (fun a => (I a).queries))
    (hI_loc : Writes s (fun a => BitEmit.table (List.ofFn fun i => encodeCircuit ((I a).localCircuit i))))
    (hv : Writes s (fun a => List.ofFn (v a)))
    (hk : Counts s k) :
    Tests s (fun a => certBeforeBool (I a) (v a) (k a)) := by
  let jFin : ∀ z : Rows k, Fin (I z.1).queries := fun z => ⟨z.2.val, z.2.isLt.trans_le (hk_le z.1)⟩
  have hj : Counts (rowInput s k) (fun z => (jFin z).val) := Counts.column s k
  have hvb : Tests (rowInput s k) (fun z => v z.1 (jFin z)) :=
    ((hv.row k).bit hj).same fun z => by simp [jFin, z.2.isLt.trans_le (hk_le z.1)]
  have hcirc : Writes (rowInput s k) (fun z => encodeCircuit ((I z.1).localCircuit (jFin z))) :=
    ((hI_loc.row k).wordAt ((hI_q.row k).same fun z => by simp) hj).eq fun z => by
      simp [jFin, z.2.isLt.trans_le (hk_le z.1)]
  have hhist : Writes (rowInput s k) (fun z => List.ofFn (history (v z.1) (jFin z))) :=
    ((hv.row k).take hj).eq fun z => by
      apply List.ext_getElem <;> simp [history, Nat.le_of_lt (jFin z).isLt]
  have hev := Tests.evalCircuit hj hcirc hhist
  exact (Tests.every hk (fun a j =>
    !(v a ⟨j.val, j.isLt.trans_le (hk_le a)⟩) ||
      ((I a).localCircuit ⟨j.val, j.isLt.trans_le (hk_le a)⟩).eval (history (v a) ⟨j.val, j.isLt.trans_le (hk_le a)⟩))
    (hvb.not.or hev)).same fun a => by
    apply Bool.eq_iff_iff.mpr
    simp only [certBeforeBool, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
    refine forall_congr' fun j => ?_
    have hlt : j.val < (I a).queries := j.isLt.trans_le (hk_le a)
    simp only [hlt, dite_true]

private theorem tests_relValid {A : Type} {s : A → List Bool}
    {I : A → ActualRankEncoding.Instance} {G : ∀ a, CertificateVerifier.Signs (I a).queries}
    {T1 : A → Nat}
    (hq : Counts s (fun a => (I a).queries))
    (hloc : Writes s (fun a => BitEmit.table (List.ofFn fun i => encodeCircuit ((I a).localCircuit i))))
    (hG : Writes s (fun a => encodeSigns (G a)))
    (hT1 : Counts s T1) :
    Tests s (fun a => relValidBool (I a) (G a) (T1 a)) := by
  let q := fun a => (I a).queries
  let S1 := rowInput s q
  let t1_1 := fun z : Rows q => T1 z.1
  let S2 := rowInput S1 t1_1
  let t1_2 := fun z : Rows t1_1 => T1 z.1.1
  let S3 := rowInput S2 t1_2
  let i3 : ∀ z : Rows t1_2, Fin (I z.1.1.1).queries := fun z => z.1.1.2
  have hq3 : Counts S3 (fun z => (I z.1.1.1).queries) := ((hq.row q).row t1_1).row t1_2
  have hloc3 := ((hloc.row q).row t1_1).row t1_2
  have hG3 : Writes S3 (fun z => encodeSigns (G z.1.1.1)) := ((hG.row q).row t1_1).row t1_2
  have hi3 : Counts S3 (fun z => (i3 z).val) := ((Counts.column s q).row t1_1).row t1_2
  have hT3 : Counts S3 (fun z => T1 z.1.1.1) := ((hT1.row q).row t1_1).row t1_2
  have ha3 : Counts S3 (fun z => z.1.2.val) := (Counts.column S1 t1_1).row t1_2
  have hb3 : Counts S3 (fun z => z.2.val) := Counts.column S2 t1_2
  have hvx : Writes S3 (fun z => List.ofFn (binaryTranscript (I z.1.1.1).queries z.1.2.val)) :=
    writes_binaryTranscript hq3 hT3 ha3 fun z => z.1.2.isLt.le
  have hvy : Writes S3 (fun z => List.ofFn (binaryTranscript (I z.1.1.1).queries z.2.val)) :=
    writes_binaryTranscript hq3 hT3 hb3 fun z => z.2.isLt.le
  have hpx : Writes S3 (fun z => List.ofFn (history (binaryTranscript (I z.1.1.1).queries z.1.2.val) (i3 z))) :=
    (hvx.take hi3).eq fun z => by apply List.ext_getElem <;> simp [history, Nat.le_of_lt (i3 z).isLt]
  have hpy : Writes S3 (fun z => List.ofFn (history (binaryTranscript (I z.1.1.1).queries z.2.val) (i3 z))) :=
    (hvy.take hi3).eq fun z => by apply List.ext_getElem <;> simp [history, Nat.le_of_lt (i3 z).isLt]
  have hci : Writes S3 (fun z => encodeCircuit ((I z.1.1.1).localCircuit (i3 z))) :=
    (hloc3.wordAt (hq3.same fun z => by simp) hi3).eq fun z => by simp [(i3 z).isLt]
  have hcx := tests_certBefore (fun z => (i3 z).isLt.le) hq3 hloc3 hvx hi3
  have hcy := tests_certBefore (fun z => (i3 z).isLt.le) hq3 hloc3 hvy hi3
  have hlt := tests_localTest hq3 hG3 hi3 hpx hpy
  have hfx := Tests.evalCircuit hi3 hci hpx
  have hfy := Tests.evalCircuit hi3 hci hpy
  have hbody := (((hcx.not.or hcy.not).or hlt.not).or hfx.not).or hfy
  let P3 : ∀ z : Rows t1_1, Fin (t1_2 z) → Bool := fun z b =>
    let vx := binaryTranscript (I z.1.1).queries z.2.val
    let vy := binaryTranscript (I z.1.1).queries b.val
    !certBeforeBool (I z.1.1) vx z.1.2.val || !certBeforeBool (I z.1.1) vy z.1.2.val ||
      !CertificateVerifier.localTest (G z.1.1) z.1.2 (history vx z.1.2) (history vy z.1.2) ||
      !((I z.1.1).localCircuit z.1.2).eval (history vx z.1.2) ||
      ((I z.1.1).localCircuit z.1.2).eval (history vy z.1.2)
  have e3 := Tests.every ((hT1.row q).row t1_1) P3 hbody
  have e2 := Tests.every (hT1.row q) (fun z a => decide (∀ b : Fin (t1_2 ⟨z, a⟩), P3 ⟨z, a⟩ b = true)) e3
  have e1 := Tests.every hq (fun a i => decide (∀ x : Fin (T1 a), ∀ b : Fin (T1 a), P3 ⟨⟨a, i⟩, x⟩ b = true))
    (e2.same fun _ => by simp [t1_2])
  exact e1.same fun a => by
    apply Bool.eq_iff_iff.mpr
    simp only [relValidBool, P3, q, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

private noncomputable def dagToSigns {n : Nat} (G : SignedDAG n) : CertificateVerifier.Signs n :=
  letI := Classical.propDecidable
  ⟨fun i j => decide (G.pos i j), fun i j => decide (G.neg i j)⟩

private theorem dagToSigns_graph {n : Nat} (G : SignedDAG n) : (dagToSigns G).graph = G := by
  classical
  cases G with
  | mk pos neg =>
    unfold dagToSigns CertificateVerifier.Signs.graph
    congr 1 <;> (funext i j; exact decide_eq_true_eq)

private def minRankRowOk (inst : ActualRankEncoding.Instance) (T1 idx : Nat) (row : List Bool) : Bool :=
  let G := readSigns inst.queries (List.ofFn (binaryTranscript (2 * (inst.queries * inst.queries)) idx))
  let kC := if inst.queries = 0 then 0 else row.length / inst.queries - 1
  !relValidBool inst G T1 ||
    ((encodeNat kC == encodeNat inst.threshold) &&
      checkWitness kC G inst.outputCircuit.eval (certifiedBit inst) row)

private def minRankCheck (x w : List Bool) : Bool :=
  match ActualRankEncoding.readInstance x, readUnary w with
  | some inst, some (T1, r1) =>
    match readUnary r1 with
    | some (T2, r2) =>
      match readFrameList T2 r2 with
      | some (ws, []) =>
        decide (T1 = 2 ^ inst.queries) && decide (T2 = 2 ^ (2 * (inst.queries * inst.queries))) &&
          (List.finRange T2).all fun idx => minRankRowOk inst T1 idx.val (ws[idx.val]?.getD [])
      | _ => false
    | none => false
  | _, _ => false

private theorem tests_minRankRow {A : Type} {s : A → List Bool}
    {I : A → ActualRankEncoding.Instance} {T1 idx : A → Nat} {row : A → List Bool}
    (hq : Counts s (fun a => (I a).queries))
    (hloc : Writes s (fun a => BitEmit.table (List.ofFn fun i => encodeCircuit ((I a).localCircuit i))))
    (hout : Writes s (fun a => encodeCircuit (I a).outputCircuit))
    (hK : Writes s (fun a => encodeNat (I a).threshold))
    (hT1 : Counts s T1) (hT2 : Counts s idx) (hcap : ∀ a, idx a ≤ idx a)
    (hrow : Writes s row) :
    Tests s (fun a => minRankRowOk (I a) (T1 a) (idx a) (row a)) := by
  let _ := hcap
  let Gof : ∀ a, CertificateVerifier.Signs (I a).queries := fun a =>
    readSigns (I a).queries (List.ofFn (binaryTranscript (2 * ((I a).queries * (I a).queries)) (idx a)))
  have h2qq := (Counts.constant s 2).mul (hq.mul hq)
  have hgb := writes_binaryTranscript h2qq hT2 hT2 (fun _ => le_rfl)
  have hGenc : Writes s (fun a => encodeSigns (Gof a)) := Writes.normalizeSigns hq hgb
  have hrel := tests_relValid hq hloc hGenc hT1
  let kCand : A → Nat := fun a => if (I a).queries = 0 then 0 else (row a).length / (I a).queries - 1
  have hkCand : Counts s kCand :=
    (Counts.ite (hq.equal (Counts.constant s 0)) (Counts.constant s 0)
      ((hrow.length.div hq).sub (Counts.constant s 1))).same fun _ => by simp [kCand]
  have hkMatch := tests_list_eq (Writes.encodeNat_of_counts hkCand) hK
  let k1 := fun a => kCand a + 1
  have hrw : Writes (rowInput s k1) (fun t : Rows k1 => List.ofFn (readTable (columns := (I t.1).queries) (row t.1) t.2)) :=
    Writes.digits (hq.row k1) (fun t => readTable (columns := (I t.1).queries) (row t.1) t.2)
      ((((hrow.row k1).row _).bit ((((Counts.column s k1).row _).mul ((hq.row k1).row _)).add (Counts.column _ _))).same
        fun t => by simp [readTable, finProdFinEquiv, List.getD_eq_getElem?_getD, Nat.mul_comm, Nat.add_comm])
  have hrowOut := Tests.evalCircuit (hq.row k1) (hout.row k1) hrw
  have hrowLeg : Tests (rowInput s k1) (fun t : Rows k1 => certifiedBit (I t.1) (readTable (row t.1) t.2)) :=
    (tests_certBefore (fun _ => le_rfl) (hq.row k1) (hloc.row k1) hrw (hq.row k1)).same fun t => by
      apply Bool.eq_iff_iff.mpr; rw [certBeforeBool_iff, certifiedBit_correct]; rfl
  have hcw := tests_checkWitness_core (out := fun a => (I a).outputCircuit.eval) (legal := fun a => certifiedBit (I a))
    hq hkCand hGenc hrow hrowOut hrowLeg
  exact (hrel.not.or (hkMatch.and hcw))

private theorem minRankVerif_exists :
    ∃ V : Generator, ∀ x w, V.generate (frame x w) = [minRankCheck x w] := by
  have hrf := (Writes.input id).readFrame_parts
  obtain ⟨hokF, hx, hw⟩ := hrf
  obtain ⟨hokI, hq, _, hloc, hout, hK⟩ := hx.readActualInstance_parts
  let xOf := fun u => ((readFrame u).map Prod.fst).getD []
  let wOf := fun u => ((readFrame u).map Prod.snd).getD []
  let I : List Bool → ActualRankEncoding.Instance := fun u => (ActualRankEncoding.readInstance (xOf u)).getD dummyActualM
  have hqI : Counts id (fun u => (I u).queries) := hq.same fun u => by
    dsimp [I, xOf, id_eq]; cases ActualRankEncoding.readInstance (((readFrame u).map Prod.fst).getD []) <;> rfl
  have hlI : Writes id (fun u => BitEmit.table (List.ofFn fun i => encodeCircuit ((I u).localCircuit i))) :=
    (Writes.branch hokI hloc (Writes.fixed id (BitEmit.table (List.ofFn fun i => encodeCircuit (dummyActualM.localCircuit i))))).eq
      fun u => by dsimp [I, xOf, id_eq]; exact opt_getD_branch _ dummyActualM _
  have hoI : Writes id (fun u => encodeCircuit (I u).outputCircuit) :=
    (Writes.branch hokI hout (Writes.fixed id (encodeCircuit dummyActualM.outputCircuit))).eq
      fun u => by dsimp [I, xOf, id_eq]; exact opt_getD_branch _ dummyActualM _
  have hKI : Writes id (fun u => encodeNat (I u).threshold) :=
    (Writes.branch hokI hK (Writes.fixed id (encodeNat dummyActualM.threshold))).eq
      fun u => by dsimp [I, xOf, id_eq]; exact opt_getD_branch _ dummyActualM _
  have hu1 := hw.readUnary_ok
  have hT1 := hw.readUnary_val
  have hr1 := hw.readUnary_rest
  have hu2 := hr1.readUnary_ok
  have hT2 := hr1.readUnary_val
  have hr2 := hr1.readUnary_rest
  let T1 := fun u => ((readUnary (wOf u)).map Prod.fst).getD 0
  let r1 := fun u => ((readUnary (wOf u)).map Prod.snd).getD []
  let T2 := fun u => ((readUnary (r1 u)).map Prod.fst).getD 0
  let r2 := fun u => ((readUnary (r1 u)).map Prod.snd).getD []
  have ht1ok := tests_is_two_pow hT1 hqI
  have h2qq := (Counts.constant id 2).mul (hqI.mul hqI)
  have ht2ok := tests_is_two_pow hT2 h2qq
  obtain ⟨hflok, hwsTab, hflsuf⟩ := Writes.readFrameList_parts hT2 hr2
  have hsuf0 := hflsuf.length.equal (Counts.constant id 0)
  let wsList : List Bool → List (List Bool) := fun u => ((readFrameList (T2 u) (r2 u)).map Prod.fst).getD []
  have hwsLen : Counts id (fun u => (wsList u).length) :=
    (Counts.ite hflok hT2 (Counts.constant id 0)).same fun u => by
      dsimp only [wsList, T2, r2, r1, wOf, id_eq]
      rcases Option.eq_none_or_eq_some (readFrameList (T2 u) (r2 u)) with hf | ⟨p, hf⟩
      · simp [T2, r2, r1, wOf] at hf; simp [hf]
      · simp [T2, r2, r1, wOf] at hf; simp [hf, readFrameList_length hf]
  have hwsTab' : Writes id (fun u => BitEmit.table (wsList u)) := hwsTab.eq fun u => by
    dsimp [wsList, T2, r2, r1, wOf, id_eq]; cases readFrameList _ _ <;> rfl
  have hrowOk := tests_minRankRow (hqI.row T2) (hlI.row T2) (hoI.row T2) (hKI.row T2)
    (hT1.row T2) (Counts.column id T2) (fun _ => le_rfl)
    ((hwsTab'.row T2).wordAt (hwsLen.row T2) (Counts.column id T2))
  have hall := Tests.every hT2 (fun u idx => minRankRowOk (I u) (T1 u) idx.val ((wsList u)[idx.val]?.getD [])) hrowOk
  have hhdr := ((hokF.and hokI).and ((hu1.and hu2).and (ht1ok.and ht2ok))).and (hflok.and hsuf0)
  obtain ⟨V, hV⟩ := hhdr.and hall
  refine ⟨V, fun x w => ?_⟩
  rw [show V.generate (frame x w) = _ from hV (frame x w)]
  have hEq : (fun u =>
      (((readFrame u).isSome && (ActualRankEncoding.readInstance (xOf u)).isSome) &&
        (((readUnary (wOf u)).isSome && (readUnary (r1 u)).isSome) &&
          (decide (T1 u = 2 ^ (I u).queries) && decide (T2 u = 2 ^ (2 * ((I u).queries * (I u).queries)))))) &&
        ((readFrameList (T2 u) (r2 u)).isSome && decide ((((readFrameList (T2 u) (r2 u)).map Prod.snd).getD []).length = 0)) &&
        decide (∀ idx : Fin (T2 u), minRankRowOk (I u) (T1 u) idx.val ((wsList u)[idx.val]?.getD []) = true)) (frame x w) =
      minRankCheck x w := by
    have hfx : xOf (frame x w) = x := by simp [xOf, readFrame_encode]
    have hfw : wOf (frame x w) = w := by simp [wOf, readFrame_encode]
    dsimp only; rw [readFrame_encode, hfx, hfw]
    simp only [Option.isSome_some, Bool.true_and, minRankCheck]
    rcases Option.eq_none_or_eq_some (ActualRankEncoding.readInstance x) with hx' | ⟨inst, hx'⟩
    · simp [hx']
    · simp only [hx', Option.isSome_some, Bool.true_and]
      have hI' : I (frame x w) = inst := by simp [I, hfx, hx']
      rw [hI']
      rcases Option.eq_none_or_eq_some (readUnary w) with h1 | ⟨⟨t1, s1⟩, h1⟩
      · simp [h1]
      · simp only [h1, Option.isSome_some, Bool.true_and]
        have hr1' : r1 (frame x w) = s1 := by simp [r1, hfw, h1]
        have hT1' : T1 (frame x w) = t1 := by simp [T1, hfw, h1]
        rw [hr1', hT1']
        rcases Option.eq_none_or_eq_some (readUnary s1) with h2 | ⟨⟨t2, s2⟩, h2⟩
        · simp [h2]
        · simp only [h2, Option.isSome_some, Bool.true_and]
          have hr2' : r2 (frame x w) = s2 := by simp [r2, hr1', h2]
          have hT2' : T2 (frame x w) = t2 := by simp [T2, hr1', h2]
          rw [hr2', hT2']
          rcases Option.eq_none_or_eq_some (readFrameList t2 s2) with h3 | ⟨⟨ws, suf⟩, h3⟩
          · simp [h3]
          · simp only [h3, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and]
            have hws' : wsList (frame x w) = ws := by simp [wsList, hT2', hr2', h3]
            rw [hws']
            cases suf with
            | nil =>
              apply Bool.eq_iff_iff.mpr
              simp only [List.length_nil, decide_true, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies]
            | cons _ _ => simp
  exact congrArg (fun b => [b]) hEq

private theorem readFrameList_of_table (xs : List (List Bool)) :
    readFrameList xs.length (BitEmit.table xs) = some (xs, []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, BitEmit.table, List.flatMap_cons, readFrameList, frame,
      List.append_nil, List.append_assoc, bind]
    rw [show unary x.length ++ (x ++ xs.flatMap fun w => unary w.length ++ w) =
        frame x (BitEmit.table xs) from by simp [frame, BitEmit.table, List.append_assoc],
      readFrame_encode, Option.bind_some, ih]
    rfl

theorem minRankHigh_in_nexp : NondeterministicTime.NEXP₂ MinRankHigh := by
  obtain ⟨V, hV⟩ := minRankVerif_exists
  let wPoly : Polynomial Nat := C 2 * X ^ 2 + C 3 * X + C 5
  refine nexp_of_poly_verifier V wPoly (fun x hxM => ?_) (fun x w hacc => ?_)
  · obtain ⟨inst, hread, hrank⟩ := hxM
    classical
    let q := inst.queries
    let mkRow : Fin (2 ^ (2 * (q * q))) → List Bool := fun idx =>
      let G := readSigns q (List.ofFn (binaryTranscript (2 * (q * q)) idx.val))
      if hv : RelativeValid G.graph inst.system then
        let hcert : ∀ v, certifiedBit inst v = true ↔ Certified (Completion G.graph inst.system) v := fun v =>
          (certifiedBit_correct inst v).trans (agreement_preserves_prefixes (completion_agrees hv) v q)
        Classical.choose ((checkWitness_iff inst.threshold G inst.outputCircuit.eval
          (Completion G.graph inst.system) completion_respects (certifiedBit inst) hcert).mpr (hrank G.graph hv))
      else []
    have hmk_spec : ∀ idx : Fin (2 ^ (2 * (q * q))),
        let G := readSigns q (List.ofFn (binaryTranscript (2 * (q * q)) idx.val))
        RelativeValid G.graph inst.system →
          checkWitness inst.threshold G inst.outputCircuit.eval (certifiedBit inst) (mkRow idx) = true := by
      intro idx G hv
      dsimp only [mkRow]
      rw [dite_eq_left hv]
      exact Classical.choose_spec ((checkWitness_iff inst.threshold G inst.outputCircuit.eval
        (Completion G.graph inst.system) completion_respects (certifiedBit inst) (fun v =>
          (certifiedBit_correct inst v).trans (agreement_preserves_prefixes (completion_agrees hv) v q))).mpr (hrank G.graph hv))
    have hmk_len : ∀ idx, (mkRow idx).length ≤ q * 2 ^ q := by
      intro idx
      let G := readSigns q (List.ofFn (binaryTranscript (2 * (q * q)) idx.val))
      by_cases hv : RelativeValid G.graph inst.system
      · exact checkWitness_length _ _ _ _ _ (hmk_spec idx hv)
      · dsimp only [mkRow]; rw [dite_eq_right hv]; exact Nat.zero_le _
    let w := unary (2 ^ q) ++ unary (2 ^ (2 * (q * q))) ++ BitEmit.table (List.ofFn mkRow)
    have hqle : q ≤ x.length := (ActualRankEncoding.exactValueProgram_spec hread).2.2.2.2.1
    refine ⟨w, ?_, ?_⟩
    · have htlen := table_length_le (List.ofFn mkRow) (q * 2 ^ q) (by
        intro y hy; obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hy; exact hmk_len idx)
      rw [List.length_ofFn] at htlen
      have hw_l : w.length ≤ (2 ^ q + 1) + (2 ^ (2 * (q * q)) + 1) + 2 ^ (2 * (q * q)) * (2 * (q * 2 ^ q) + 1) := by
        simp only [w, List.length_append, unary_length]; omega
      have hql : 2 * q + 1 ≤ 2 ^ (2 * q + 1) := Nat.lt_two_pow_self.le
      have h1 : 2 ^ q ≤ 2 ^ (2 * (q * q) + 3 * q + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (2 * (q * q)) ≤ 2 ^ (2 * (q * q) + 3 * q + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (2 * (q * q)) * (2 * (q * 2 ^ q) + 1) ≤ 2 ^ (2 * (q * q) + 3 * q + 3) := by
        have ha : 2 * (q * 2 ^ q) + 1 ≤ 2 ^ (3 * q + 3) := by
          have hq2 : q < 2 ^ q := Nat.lt_two_pow_self
          have : 2 ^ (3 * q + 3) = 8 * (2 ^ q * (2 ^ q * 2 ^ q)) := by
            rw [Nat.pow_add, show 3 * q = q + (q + q) by omega, Nat.pow_add, Nat.pow_add]; ring
          have := Nat.one_le_two_pow (n := q)
          nlinarith
        rw [Nat.add_assoc, Nat.pow_add]; exact Nat.mul_le_mul_left _ ha
      have h4 : 4 * 2 ^ (2 * (q * q) + 3 * q + 3) = 2 ^ (2 * (q * q) + 3 * q + 5) := by
        rw [Nat.pow_add]; ring
      have h5 : 2 * (q * q) + 3 * q + 5 ≤ wPoly.eval x.length := by
        simp only [wPoly, eval_add, eval_mul, eval_C, eval_X, sq]; nlinarith
      have h6 : 2 ^ 3 ≤ 2 ^ (2 * (q * q) + 3 * q + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact (hw_l.trans (by omega : _ ≤ 4 * 2 ^ (2 * (q * q) + 3 * q + 3))).trans
        (h4 ▸ Nat.pow_le_pow_right (by omega) h5)
    · rw [hV x w, List.headD_cons]
      have hu1' : readUnary w = some (2 ^ q, unary (2 ^ (2 * (q * q))) ++ BitEmit.table (List.ofFn mkRow)) := by
        simp [w, List.append_assoc]
      have hu2' : readUnary (unary (2 ^ (2 * (q * q))) ++ BitEmit.table (List.ofFn mkRow)) =
          some (2 ^ (2 * (q * q)), BitEmit.table (List.ofFn mkRow)) := readUnary_encode _ _
      have hfl' : readFrameList (2 ^ (2 * (q * q))) (BitEmit.table (List.ofFn mkRow)) = some (List.ofFn mkRow, []) := by
        have := readFrameList_of_table (List.ofFn mkRow); rwa [List.length_ofFn] at this
      simp only [minRankCheck, hread, hu1', hu2', hfl', q, decide_true, Bool.true_and,
        List.all_eq_true, List.mem_finRange, true_implies]
      intro idx
      simp only [minRankRowOk, List.getElem?_ofFn, idx.isLt, dite_true, Option.getD_some]
      by_cases hr : relValidBool inst (readSigns q (List.ofFn (binaryTranscript (2 * (q * q)) idx.val))) (2 ^ q) = true
      · have hcw_ok := hmk_spec idx ((relValidBool_iff inst _).mp hr)
        have hkeq : (if q = 0 then 0 else (mkRow idx).length / q - 1) = inst.threshold := by
          unfold checkWitness at hcw_ok; split at hcw_ok
          · rename_i hs
            by_cases h0 : q = 0
            · simp only [h0, ite_true]; rw [h0] at hs; simp only [Nat.pow_zero] at hs; omega
            · simp only [h0, ite_false]; exact by rw [hs.2, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h0), Nat.add_sub_cancel]
          · cases hcw_ok
        simp only [q] at hkeq hcw_ok ⊢
        simp [hkeq, hcw_ok]
      · have hrf' : relValidBool inst (readSigns inst.queries (List.ofFn (binaryTranscript (2 * (inst.queries * inst.queries)) idx.val))) (2 ^ inst.queries) = false :=
          Bool.eq_false_iff.mpr hr
        simp [hrf']
  · rw [hV x w, List.headD_cons] at hacc
    unfold minRankCheck at hacc
    cases hread : ActualRankEncoding.readInstance x with
    | none => simp [hread] at hacc
    | some inst =>
      cases hu1' : readUnary w with
      | none => simp [hread, hu1'] at hacc
      | some p1 =>
        rcases p1 with ⟨T1, r1⟩
        cases hu2' : readUnary r1 with
        | none => simp [hread, hu1', hu2'] at hacc
        | some p2 =>
          rcases p2 with ⟨T2, r2⟩
          cases hfl' : readFrameList T2 r2 with
          | none => simp [hread, hu1', hu2', hfl'] at hacc
          | some p3 =>
            rcases p3 with ⟨ws, suf⟩
            cases suf with
            | cons _ _ => simp [hread, hu1', hu2', hfl'] at hacc
            | nil =>
              simp only [hread, hu1', hu2', hfl', Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, List.mem_finRange, true_implies] at hacc
              obtain ⟨⟨rfl, rfl⟩, hall_ok⟩ := hacc
              refine ⟨inst, hread, fun G hrv => ?_⟩
              let Gs := dagToSigns G
              have hGg : Gs.graph = G := dagToSigns_graph G
              let bits := encodeSigns Gs
              have hbl : bits.length = 2 * (inst.queries * inst.queries) := encodeSigns_length Gs
              let idxNat := readNat bits
              have hidx_lt : idxNat < 2 ^ (2 * (inst.queries * inst.queries)) := by
                rw [← hbl]; exact binary_bound _
              have hstep := hall_ok ⟨idxNat, hidx_lt⟩
              have hofFn : List.ofFn (binaryTranscript (2 * (inst.queries * inst.queries)) idxNat) = bits := by
                rw [← hbl]; exact list_ofFn_binaryTranscript_readNat bits
              have hGs_eq : readSigns inst.queries (List.ofFn (binaryTranscript (2 * (inst.queries * inst.queries)) idxNat)) = Gs := by
                rw [hofFn]; simpa [bits] using readSigns_encode Gs []
              have hrel_t : relValidBool inst Gs (2 ^ inst.queries) = true :=
                (relValidBool_iff inst Gs).mpr (hGg.symm ▸ hrv)
              simp only [minRankRowOk, hGs_eq, hrel_t, Bool.not_true, Bool.false_or,
                Bool.and_eq_true, beq_iff_eq] at hstep
              obtain ⟨hkeq, hcw_t⟩ := hstep
              have hk : (if inst.queries = 0 then 0 else (ws[idxNat]?.getD []).length / inst.queries - 1) = inst.threshold := by
                have := congrArg readNat hkeq; simpa [readNat_encode] using this
              rw [hk] at hcw_t
              have hcert : ∀ v, certifiedBit inst v = true ↔ Certified (Completion Gs.graph inst.system) v := fun v =>
                (certifiedBit_correct inst v).trans (agreement_preserves_prefixes (completion_agrees (hGg.symm ▸ hrv)) v inst.queries)
              rw [← hGg]
              exact (checkWitness_iff inst.threshold Gs inst.outputCircuit.eval (Completion Gs.graph inst.system)
                completion_respects (certifiedBit inst) hcert).mp ⟨_, hcw_t⟩

/-! ### `exactMinRankBits` and `exactMinRank` in `InFPNEXP₂` -/

theorem exactMinRankBits_in_fpnexp : InFPNEXP₂ exactMinRankBits := by
  refine ⟨MinRankHigh, minRankHigh_in_nexp, BitOracleTime.actualMachine, BitOracleTime.actualClock, fun raw => ?_⟩
  let answer := BitOracleTime.characteristic MinRankHigh
  have hstep : BitOracleTime.actualMachine.step answer = RankSearchTM.step answer := by
    funext c; rcases c with ⟨label, state, tapes⟩
    cases label with
    | none => rfl
    | some l =>
      cases l <;> try rfl
      case search l =>
        cases l <;> try rfl
        simp only [BitOracleTime.Machine.step, BitOracleTime.actualMachine, RankSearchTM.step, TM2.stepAux,
          ite_true]
        let key : RankSearchTM.Stack := .search (.source .selected)
        exact congrArg (fun bits => some (TM2.Cfg.mk (some (RankSearchTM.Label.search .drain))
          (RankSearchTM.Register.bit none) (Function.update tapes key (answer bits :: tapes key))))
          (List.map_id (tapes (.search .query)))
  have hstop : ∀ c, RankSearchTM.step answer c = none → c.l = none := by
    rintro ⟨l, r, t⟩ hs
    cases l with
    | none => rfl
    | some l =>
      rw [← hstep] at hs
      change (if BitOracleTime.actualMachine.calls l then some _ else some _) = none at hs
      split at hs <;> cases hs
  have hclock : BitOracleTime.actualClock.eval raw.length = RankSearchTM.timeBound raw.length := by
    simp [BitOracleTime.actualClock, RankSearchTM.timeBound]
  have hrun_cast : ∀ c, Nonempty (EvalsToInTime (RankSearchTM.step answer) (initList RankSearchTM.machine raw)
      (some c) (RankSearchTM.timeBound raw.length)) →
      Nonempty (EvalsToInTime (BitOracleTime.actualMachine.step answer)
        (initList BitOracleTime.actualMachine.base (raw.map BitOracleTime.actualMachine.inputAlphabet.symm))
        (some c) (BitOracleTime.actualClock.eval raw.length)) := by
    intro c hr; rw [hstep, hclock]
    have hmap : raw.map BitOracleTime.actualMachine.inputAlphabet.symm = raw := List.map_id raw
    change Nonempty (EvalsToInTime (RankSearchTM.step answer)
      (initList RankSearchTM.machine (raw.map BitOracleTime.actualMachine.inputAlphabet.symm)) _ _)
    rw [hmap]; exact hr
  cases h : ActualRankEncoding.readInstance raw with
  | none =>
    obtain ⟨c, run, stop, out⟩ := RankSearchTM.run_rejected answer h
    refine ⟨c, hrun_cast c run, hstop c stop, ?_⟩
    change (c.stk (.search .output)).map id = exactMinRankBits raw
    rw [List.map_id, out]; simp [exactMinRankBits, h]
  | some I =>
    obtain ⟨signs, suffix, hraw, hsplit, _, hread⟩ := rawThresholdLayout h
    let header := unary I.queries ++ signs ++
      (encodeFields (fun i => encodeCircuit (I.localCircuit i)) ++ encodeCircuit I.outputCircuit)
    have hquery (bits : List Bool) : answer (header ++ bits) = decide (readNat bits ≤ exactMinRankVal I) := by
      unfold answer BitOracleTime.characteristic
      refine decide_eq_decide.mpr ?_
      constructor
      · rintro ⟨J, hJ, hall⟩
        rw [hread bits, Option.some.injEq] at hJ; subst hJ
        obtain ⟨G, hv, hr⟩ := (exactMinRankVal_spec I).1
        exact hr.2 _ (hall G hv)
      · intro hle
        obtain ⟨J, hJ, hall⟩ := (minRankHigh_iff { I with threshold := readNat bits }).mpr hle
        rw [ActualRankEncoding.readInstance_encode, Option.some.injEq] at hJ; subst hJ
        exact ⟨_, hread bits, hall⟩
    have hwidth := (ActualRankEncoding.exactValueProgram_spec h).2.2.2.2.1
    obtain ⟨c, run, stop, out⟩ := RankSearchTM.run_decoded answer I raw header signs suffix hraw hsplit hwidth
    refine ⟨c, hrun_cast c run, hstop c stop, ?_⟩
    change (c.stk (.search .output)).map id = exactMinRankBits raw
    rw [List.map_id]; simp only [exactMinRankBits, h]
    have hlen : (c.stk (.search .output)).length = I.queries := by simp [out, RankBisectionTM.searchBits_length]
    have hval : readNat (c.stk (.search .output)) = exactMinRankVal I := by
      rw [out, RankBisectionTM.searchBits_eval answer (fun cut => decide (cut ≤ exactMinRankVal I)) header I.queries hquery]
      exact OracleDiagonal.rankSearch_ordered 0 I.queries (exactMinRankVal I) (Nat.zero_le _)
        (by simpa using exactMinRankVal_lt_two_pow I)
    have hrt := list_ofFn_binaryTranscript_readNat (c.stk (.search .output))
    rw [hlen, hval] at hrt; exact hrt.symm

theorem r3_metric_minRank_to_bits : Krentel.MetricReduction exactMinRank exactMinRankBits := by
  let S := fun w : List Bool => frame w (exactMinRankBits w)
  have hv : Writes S exactMinRankBits := (Writes.input S).readFrame_parts.2.2.eq fun w => by simp [S, readFrame_encode]
  refine metricReduction_on BitEmit.self hv.stripLeadingFalse fun w => ?_
  rw [stripLeadingFalse_readNat]
  unfold exactMinRank exactMinRankBits
  cases hr : ActualRankEncoding.readInstance w with
  | none => exact encodeNat_zero_eq.symm
  | some I =>
    rw [readNat_ofFn, binaryValue_encode, Nat.mod_eq_of_lt (exactMinRankVal_lt_two_pow I)]

theorem r3_metric_bits_to_minRank : Krentel.MetricReduction exactMinRankBits exactMinRank := by
  let S := fun w : List Bool => frame w (exactMinRank w)
  have hrf := (Writes.input S).readFrame_parts
  have hw : Writes S id := hrf.2.1.eq fun w => by simp [S, readFrame_encode]
  have hv : Writes S exactMinRank := hrf.2.2.eq fun w => by simp [S, readFrame_encode]
  have hq := hw.readActualInstance_parts.2.1
  refine metricReduction_on BitEmit.self ((Writes.zeros (hq.sub hv.length)).append hv) fun w => ?_
  unfold exactMinRank exactMinRankBits
  cases hr : ActualRankEncoding.readInstance w with
  | none => simp [id_eq, hr]
  | some I =>
    simp only [id_eq, hr, Option.map_some, Option.getD_some]
    have hsz : (encodeNat (exactMinRankVal I)).length ≤ I.queries := by
      rw [encodeNat_length]; exact Nat.size_le.mpr (exactMinRankVal_lt_two_pow I)
    let pad := List.replicate (I.queries - (encodeNat (exactMinRankVal I)).length) false ++
      encodeNat (exactMinRankVal I)
    have hlen : pad.length = I.queries := by simp only [pad, List.length_append, List.length_replicate]; omega
    have hrn : readNat pad = exactMinRankVal I := by
      dsimp only [pad]; rw [readNat_append, readNat_encode]
      have hz : ∀ m, readNat (List.replicate m false) = 0 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [List.replicate_succ', readNat_append, ih]; rfl
      rw [hz]; simp
    have hrt := list_ofFn_binaryTranscript_readNat pad
    rwa [hlen, hrn] at hrt

theorem exactMinRank_in_fpnexp : InFPNEXP₂ exactMinRank :=
  fpnexp_of_metric_reduction r3_metric_minRank_to_bits exactMinRankBits_in_fpnexp

end NPOracle.ReverseGame
