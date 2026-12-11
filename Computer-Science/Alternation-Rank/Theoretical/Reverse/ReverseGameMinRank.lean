import Theoretical.Reverse.ReverseGameComplexity
import Paper.OptimalCertifiedRank
import Theoretical.Rank.RankSearchTM
import Theoretical.Rank.RankRawThresholdHeader
import Theoretical.Rank.ActualRankEncoding

namespace NPOracle.ReverseGame

open Turing StateTransition Polynomial ThresholdEncoding ActualRankEncoding
  SATQueryCertificate ProjectionBucket BitEmit

/-! ### Reusable `BitEmit` list equality and `checkWitness` testers -/

theorem tests_list_eq {A : Type} {s w₁ w₂ : A → List Bool}
    (h1 : Writes s w₁) (h2 : Writes s w₂) : Tests s (fun a => w₁ a == w₂ a) := by
  have heq := (h1.length.equal h2.length).and
    (Tests.every h1.length (fun a i => (w₁ a)[i.val]?.getD false == (w₂ a)[i.val]?.getD false)
      (((h1.row _).bit (Counts.column s _)).beq' ((h2.row _).bit (Counts.column s _))))
  refine heq.same fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have h := hall ⟨i, hi1⟩
    simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some] at h
    exact h
  · intro he; rw [he]; exact ⟨rfl, fun _ => rfl⟩

theorem encodeNat_two_pow (m : Nat) : encodeNat (2 ^ m) = true :: List.replicate m false := by
  have h1 : (true :: List.replicate m false).length = m + 1 := by simp
  have h2 : readNat (true :: List.replicate m false) = 2 ^ m := by
    have := readNat_append [true] (List.replicate m false)
    rw [List.singleton_append] at this; rw [this, List.length_replicate]
    have hz : ∀ k, readNat (List.replicate k false) = 0 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ', readNat_append, ih]; rfl
    rw [hz m]; simp [readNat, binaryValue]
  have hsz : (encodeNat (2 ^ m)).length = m + 1 := by
    rw [encodeNat_length]
    have hlo := Nat.lt_size.mpr (le_refl (2 ^ m))
    have hhi := Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))
    omega
  have hrt : ∀ l : List Bool, List.ofFn (binaryTranscript l.length (readNat l)) = l := fun l => by
    unfold readNat; rw [encode_binaryValue, List.ofFn_get]
  have e1 := hrt (encodeNat (2 ^ m)); rw [hsz, readNat_encode] at e1
  have e2 := hrt (true :: List.replicate m false); rw [h1, h2] at e2
  exact e1.symm.trans e2

theorem tests_is_two_pow {A : Type} {s : A → List Bool} {T m : A → Nat}
    (hT : Counts s T) (hm : Counts s m) : Tests s (fun a => decide (T a = 2 ^ m a)) := by
  have h := tests_list_eq (Writes.encodeNat_of_counts hT)
    ((Writes.fixed s [true]).append (Writes.zeros hm))
  refine h.same fun a => ?_
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq, List.singleton_append, ← encodeNat_two_pow]
  constructor
  · intro he; have := congrArg readNat he; simpa [readNat_encode] using this
  · intro he; rw [he]

theorem tests_localTest {A : Type} {s : A → List Bool} {n : A → Nat}
    {G : ∀ a, CertificateVerifier.Signs (n a)} {i : ∀ a, Fin (n a)}
    {p q : ∀ a, History (i a)}
    (hn : Counts s n) (hG : Writes s (fun a => encodeSigns (G a)))
    (hi : Counts s (fun a => (i a).val))
    (hp : Writes s (fun a => List.ofFn (p a)))
    (hq : Writes s (fun a => List.ofFn (q a))) :
    Tests s (fun a => CertificateVerifier.localTest (G a) (i a) (p a) (q a)) := by
  let m := fun a => (i a).val
  have hpos := Tests.signPos (hn.row m) (hG.row m) (hi.row m)
    (j := fun z : Rows m => z.2) (Counts.column s m)
  have hneg := Tests.signNeg (hn.row m) (hG.row m) (hi.row m)
    (j := fun z : Rows m => z.2) (Counts.column s m)
  have hpj : Tests (rowInput s m) (fun z : Rows m => p z.1 z.2) :=
    ((hp.row m).bit (Counts.column s m)).same fun z => by
      have hlt : z.2.val < (i z.1).val := z.2.isLt; simp [hlt]
  have hqj : Tests (rowInput s m) (fun z : Rows m => q z.1 z.2) :=
    ((hq.row m).bit (Counts.column s m)).same fun z => by
      have hlt : z.2.val < (i z.1).val := z.2.isLt; simp [hlt]
  have imp1 := hpos.not.or (hpj.not.or hqj)
  have imp2 := hneg.not.or (hqj.not.or hpj)
  exact (Tests.every hi (fun a j =>
    (!(G a).positive (i a) j || (!p a j || q a j)) && (!(G a).negative (i a) j || (!q a j || p a j)))
    (imp1.and imp2)).same fun a => by
    apply Bool.eq_iff_iff.mpr; simp [CertificateVerifier.localTest, CertificateVerifier.implies, List.all_eq_true]

theorem tests_pairTest {A : Type} {s : A → List Bool} {n : A → Nat}
    {G : ∀ a, CertificateVerifier.Signs (n a)} {x y : ∀ a, Transcript (n a)}
    (hn : Counts s n) (hG : Writes s (fun a => encodeSigns (G a)))
    (hx : Writes s (fun a => List.ofFn (x a)))
    (hy : Writes s (fun a => List.ofFn (y a))) :
    Tests s (fun a => CertificateVerifier.pairTest (G a) (x a) (y a)) := by
  have hi := Counts.column s n
  have hxi : Tests (rowInput s n) (fun z : Rows n => x z.1 z.2) :=
    ((hx.row n).bit hi).same fun z => by simp [z.2.isLt]
  have hyi : Tests (rowInput s n) (fun z : Rows n => y z.1 z.2) :=
    ((hy.row n).bit hi).same fun z => by simp [z.2.isLt]
  have hpx : Writes (rowInput s n) (fun z : Rows n => List.ofFn (history (x z.1) z.2)) :=
    ((hx.row n).take hi).eq fun z => by apply List.ext_getElem <;> simp [Nat.le_of_lt z.2.isLt, history]
  have hpy : Writes (rowInput s n) (fun z : Rows n => List.ofFn (history (y z.1) z.2)) :=
    ((hy.row n).take hi).eq fun z => by apply List.ext_getElem <;> simp [Nat.le_of_lt z.2.isLt, history]
  have hlt := tests_localTest (hn.row n) (hG.row n) hi hpx hpy
  exact (Tests.every hn (fun a j =>
    !x a j || (!CertificateVerifier.localTest (G a) j (history (x a) j) (history (y a) j) || y a j))
    (hxi.not.or (hlt.not.or hyi))).same fun a => by
    apply Bool.eq_iff_iff.mpr; simp [CertificateVerifier.pairTest, CertificateVerifier.implies, List.all_eq_true]

theorem tests_checkWitness_core {A : Type} {s : A → List Bool} {n k : A → Nat}
    {G : ∀ a, CertificateVerifier.Signs (n a)}
    {out legal : ∀ a, Transcript (n a) → Bool} {bits : A → List Bool}
    (hn : Counts s n) (hk : Counts s k)
    (hG : Writes s (fun a => encodeSigns (G a))) (hbits : Writes s bits)
    (hout : Tests (rowInput s (fun a => k a + 1)) (fun z => out z.1 (readTable (bits z.1) z.2)))
    (hleg : Tests (rowInput s (fun a => k a + 1)) (fun z => legal z.1 (readTable (bits z.1) z.2))) :
    Tests s (fun a => checkWitness (k a) (G a) (out a) (legal a) (bits a)) := by
  let k1 := fun a => k a + 1
  have hk1 : Counts s k1 := hk.add (Counts.constant s 1)
  have hrow_word : Writes (rowInput s k1) (fun z : Rows k1 => List.ofFn (readTable (columns := n z.1) (bits z.1) z.2)) := by
    refine Writes.digits (hn.row k1) (fun z => readTable (columns := n z.1) (bits z.1) z.2) ?_
    have hi := (Counts.column s k1).row (fun z : Rows k1 => n z.1)
    have hj := Counts.column (rowInput s k1) (fun z : Rows k1 => n z.1)
    have hnn := (hn.row k1).row (fun z : Rows k1 => n z.1)
    exact (((hbits.row k1).row _).bit ((hi.mul hnn).add hj)).same fun w => by
      simp only [readTable, finProdFinEquiv, Equiv.coe_fn_mk, List.getD_eq_getElem?_getD, Nat.mul_comm, Nat.add_comm]
  have hlt_pow : Tests s (fun a => decide (k a < 2 ^ n a)) :=
    ((Writes.encodeNat_of_counts hk).length.le hn).same fun a => by
      rw [encodeNat_length]; exact decide_eq_decide.mpr Nat.size_le
  have hlen_ok : Tests s (fun a => decide ((bits a).length = k1 a * n a)) :=
    hbits.length.equal (hk1.mul hn)
  have hzero : Tests s (fun a => (List.finRange (n a)).all fun i => !(readTable (bits a) (0 : Fin (k1 a)) i)) := by
    have t := Tests.every hn (fun a i => !(readTable (bits a) (0 : Fin (k1 a)) i))
      (((hbits.row n).bit (Counts.column s n)).not.same fun z => by
        simp [readTable, List.getD_eq_getElem?_getD])
    exact t.same fun a => by apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  have halt : Tests s (fun a => (List.finRange (k a)).all fun i =>
      Bool.xor (out a (readTable (bits a) i.castSucc)) (out a (readTable (bits a) i.succ))) := by
    have ha := hout.pull (fun z : Rows k => (⟨z.1, z.2.castSucc⟩ : Rows k1))
      ((Counts.column s k).unary.append ((Writes.input s).row k))
    have hb := hout.pull (fun z : Rows k => (⟨z.1, z.2.succ⟩ : Rows k1))
      (((Counts.column s k).add (Counts.constant _ 1)).unary.append ((Writes.input s).row k))
    have ha' : Tests (rowInput s k) (fun z : Rows k => out z.1 (readTable (bits z.1) z.2.castSucc)) := ha
    have hb' : Tests (rowInput s k) (fun z : Rows k => out z.1 (readTable (bits z.1) z.2.succ)) := hb
    exact (Tests.every hk (fun a i =>
      Bool.xor (out a (readTable (bits a) i.castSucc)) (out a (readTable (bits a) i.succ)))
      (ha'.xor hb')).same fun a => by
      apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  have hrows : Tests s (fun a => (List.finRange (k1 a)).all fun i =>
      legal a (readTable (bits a) i) && (List.finRange (k1 a)).all fun j =>
        CertificateVerifier.implies (decide (i < j))
          (CertificateVerifier.pairTest (G a) (readTable (bits a) i) (readTable (bits a) j))) := by
    let k1' : Rows k1 → Nat := fun z => k1 z.1
    let s2 := rowInput (rowInput s k1) k1'
    have hkeyJ : Writes s2 (fun w : Rows k1' => rowInput s k1 ⟨w.1.1, w.2⟩) :=
      (Counts.column _ _).unary.append (((Writes.input s).row k1).row _)
    have hvi := hrow_word.row (fun z : Rows k1 => k1 z.1)
    have hvj : Writes s2 (fun w : Rows k1' => List.ofFn (readTable (bits w.1.1) w.2)) :=
      hrow_word.pull (fun w : Rows k1' => ⟨w.1.1, w.2⟩) hkeyJ
    have hpt := tests_pairTest ((hn.row k1).row _) ((hG.row k1).row _) hvi hvj
    have hlt := ((Counts.column s k1).row (fun z : Rows k1 => k1 z.1)).lt (Counts.column _ _)
    have hinner := Tests.every (hk1.row k1) (fun z j =>
      !decide (z.2.val < j.val) || CertificateVerifier.pairTest (G z.1) (readTable (bits z.1) z.2) (readTable (bits z.1) j))
      (hlt.not.or hpt)
    exact (Tests.every hk1 (fun a i =>
      legal a (readTable (bits a) i) && decide (∀ j : Fin (k1 a),
        (!decide (i.val < j.val) || CertificateVerifier.pairTest (G a) (readTable (bits a) i) (readTable (bits a) j)) = true))
      (hleg.and hinner)).same fun a => by
      apply Bool.eq_iff_iff.mpr
      simp only [CertificateVerifier.implies, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.and_eq_true, decide_eq_true_eq, Fin.lt_def]
  refine ((hlt_pow.and hlen_ok).and ((hzero.and halt).and hrows)).same fun a => ?_
  unfold checkWitness CertificateVerifier.check
  by_cases h : k a < 2 ^ n a ∧ (bits a).length = (k a + 1) * n a
  · simp [h.1, h.2, k1]
  · have hf : (decide (k a < 2 ^ n a) && decide ((bits a).length = k1 a * n a)) = false := by
      cases h1 : decide (k a < 2 ^ n a) <;> cases h2 : decide ((bits a).length = k1 a * n a) <;> simp_all [k1]
    simp [h, hf]

/-! ### `nexp_has_poly_verifier` via `GlobalRankEncoding.Language` -/

private def dummyGlobalC : GlobalRankEncoding.Instance :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, BooleanCircuit.constant 0 false, 0⟩

theorem nexp_has_poly_verifier {L : List Bool → Prop} (hL : NondeterministicTime.NEXP₂ L) :
    ∃ (V : Generator) (wLen : Polynomial Nat),
      (∀ x w, V.generate (frame x w) = [true] ∨ V.generate (frame x w) = [false]) ∧
      (∀ x, L x → ∃ w, w.length ≤ 2 ^ wLen.eval x.length ∧ V.generate (frame x w) = [true]) ∧
      (∀ x w, V.generate (frame x w) = [true] → L x) := by
  obtain ⟨f, ⟨F⟩, hiff⟩ := NondeterministicTime.global_rank_complete.2 L hL
  obtain ⟨Gf, hGf⟩ := gen_of_tm2 F
  let S := fun u : List Bool => u
  have hrf := (Writes.input S).readFrame_parts
  have hokF := hrf.1
  have hx : Writes S (fun u => ((readFrame u).map Prod.fst).getD []) := hrf.2.1
  have hw : Writes S (fun u => ((readFrame u).map Prod.snd).getD []) := hrf.2.2
  have hfx := hx.map ⟨Gf, rfl⟩
  obtain ⟨hokI, hq, hG, hout, hK⟩ := hfx.readGlobalInstance_parts
  let I : List Bool → GlobalRankEncoding.Instance := fun u =>
    (GlobalRankEncoding.readInstance (f (((readFrame u).map Prod.fst).getD []))).getD dummyGlobalC
  have hqI : Counts S (fun u => (I u).queries) := hq.same fun u => by
    dsimp [I]; rw [hGf]; cases GlobalRankEncoding.readInstance _ <;> rfl
  have hGI : Writes S (fun u => encodeSigns (I u).signs) :=
    (Writes.branch hokI hG (Writes.fixed S (encodeSigns dummyGlobalC.signs))).eq fun u => by
      dsimp [I, S]; rw [hGf]; exact opt_getD_branch _ dummyGlobalC (fun g => encodeSigns g.signs)
  have hoI : Writes S (fun u => encodeCircuit (I u).outputCircuit) :=
    (Writes.branch hokI hout (Writes.fixed S (encodeCircuit dummyGlobalC.outputCircuit))).eq fun u => by
      dsimp [I, S]; rw [hGf]; exact opt_getD_branch _ dummyGlobalC (fun g => encodeCircuit g.outputCircuit)
  have hKI : Writes S (fun u => encodeNat (I u).threshold) :=
    (Writes.branch hokI hK (Writes.fixed S (encodeNat dummyGlobalC.threshold))).eq fun u => by
      dsimp [I, S]; rw [hGf]; exact opt_getD_branch _ dummyGlobalC (fun g => encodeNat g.threshold)
  let wBits := fun u => ((readFrame u).map Prod.snd).getD []
  let kCand := fun u => if (I u).queries = 0 then 0 else (wBits u).length / (I u).queries - 1
  have hkCand : Counts S kCand :=
    (Counts.ite (hqI.equal (Counts.constant S 0)) (Counts.constant S 0)
      ((hw.length.div hqI).sub (Counts.constant S 1))).same fun u => by simp [kCand, wBits]
  have hkMatch : Tests S (fun u => encodeNat (kCand u) == encodeNat (I u).threshold) :=
    tests_list_eq (Writes.encodeNat_of_counts hkCand) hKI
  have hrowOut : Tests (rowInput S (fun u => kCand u + 1))
      (fun z => (I z.1).outputCircuit.eval (readTable (wBits z.1) z.2)) := by
    let k1 := fun u => kCand u + 1
    have hrw : Writes (rowInput S k1) (fun z : Rows k1 => List.ofFn (readTable (columns := (I z.1).queries) (wBits z.1) z.2)) := by
      refine Writes.digits (hqI.row k1) (fun z => readTable (columns := (I z.1).queries) (wBits z.1) z.2) ?_
      exact (((hw.row k1).row _).bit (((Counts.column S k1).row _).mul ((hqI.row k1).row _) |>.add (Counts.column _ _))).same
        fun t => by simp [readTable, finProdFinEquiv, List.getD_eq_getElem?_getD, wBits, Nat.mul_comm, Nat.add_comm]
    exact Tests.evalCircuit (hqI.row k1) (hoI.row k1) hrw
  have hcw := tests_checkWitness_core (out := fun a => (I a).outputCircuit.eval) (legal := fun _ _ => true)
    hqI hkCand hGI (hw : Writes S wBits) hrowOut (Tests.fixed _ true)
  obtain ⟨V, hV⟩ := (hokF.and hokI).and (hkMatch.and hcw)
  refine ⟨V, C 2 * BitMachineCompose.sizeBound F + C 4,
    fun x w => by rw [hV (frame x w)]; exact (show ∀ b : Bool, [b] = [true] ∨ [b] = [false] from by decide) _,
    fun x hxL => ?_, fun x w hacc => ?_⟩
  · have hlang := (hiff x).mp hxL
    obtain ⟨inst, hread, hacc⟩ := hlang
    obtain ⟨w, hw⟩ := (checkWitness_iff inst.threshold inst.signs inst.outputCircuit.eval
      (topSystem inst.queries) (fun _ _ _ _ _ => trivial) (fun _ => true)
      (fun _ => ⟨fun _ _ _ _ => trivial, fun _ => rfl⟩)).mpr hacc
    have hwlen := checkWitness_length _ _ _ _ _ hw
    have hqle : inst.queries ≤ (f x).length := (GlobalRankEncoding.exactValueProgram_spec hread).2.2.2.1
    have hflen : (f x).length ≤ (BitMachineCompose.sizeBound F).eval x.length :=
      BitMachineCompose.output_length F x
    refine ⟨w, ?_, ?_⟩
    · have h1 : inst.queries < 2 ^ inst.queries := Nat.lt_two_pow_self
      have h2 : inst.queries * 2 ^ inst.queries ≤ 2 ^ (2 * inst.queries) := by
        rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_le_mul_right _ h1.le
      have h3 : 2 * inst.queries ≤ (C 2 * BitMachineCompose.sizeBound F + C 4).eval x.length := by
        simp only [eval_add, eval_mul, eval_C]; omega
      exact hwlen.trans (h2.trans (Nat.pow_le_pow_right (by omega) h3))
    · rw [hV (frame x w)]
      have hI : I (frame x w) = inst := by simp [I, readFrame_encode, hread]
      have hwb : wBits (frame x w) = w := by simp [wBits, readFrame_encode]
      have hkeq : kCand (frame x w) = inst.threshold := by
        unfold checkWitness at hw; split at hw
        · rename_i hs; dsimp [kCand]; rw [hI, hwb]
          by_cases h0 : inst.queries = 0
          · simp [h0] at hs ⊢; exact hs.1.symm |> fun _ => by omega
          · simp only [h0, ↓reduceIte, hs.2, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h0), Nat.add_sub_cancel]
        · cases hw
      have ht : (((readFrame (frame x w)).isSome &&
          (GlobalRankEncoding.readInstance (Gf.generate (((readFrame (frame x w)).map Prod.fst).getD []))).isSome) &&
          ((encodeNat (kCand (frame x w)) == encodeNat (I (frame x w)).threshold) &&
          checkWitness (kCand (frame x w)) (I (frame x w)).signs (I (frame x w)).outputCircuit.eval (fun _ => true) (wBits (frame x w)))) = true := by
        simp only [readFrame_encode, Option.isSome_some, Option.map_some, Option.getD_some, hGf, hread,
          Bool.true_and, hkeq, hwb]
        generalize I (frame x w) = J at hI ⊢; subst hI; simp [hw]
      exact congrArg (fun b => [b]) ht
  · rw [hV (frame x w), List.cons.injEq] at hacc
    have ht := hacc.1
    dsimp only [S] at ht
    simp only [readFrame_encode, Option.isSome_some, Option.map_some, Option.getD_some, hGf,
      Bool.true_and, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨hreadS, hkeq, hcw_t⟩ := ht
    cases hread : GlobalRankEncoding.readInstance (f x) with
    | none => rw [hread] at hreadS; cases hreadS
    | some inst =>
      have hI : I (frame x w) = inst := by simp [I, readFrame_encode, hread]
      have hwb : wBits (frame x w) = w := by simp [wBits, readFrame_encode]
      have hk : kCand (frame x w) = inst.threshold := by
        have := congrArg readNat hkeq; rwa [readNat_encode, readNat_encode, hI] at this
      have hcw' : checkWitness inst.threshold inst.signs inst.outputCircuit.eval (fun _ => true) w = true := by
        rwa [hk, hI] at hcw_t
      apply (hiff x).mpr
      refine ⟨inst, hread, (checkWitness_iff inst.threshold inst.signs inst.outputCircuit.eval
        (topSystem inst.queries) (fun _ _ _ _ _ => trivial) (fun _ => true)
        (fun _ => ⟨fun _ _ _ _ => trivial, fun _ => rfl⟩)).mp ⟨w, hcw'⟩⟩

end NPOracle.ReverseGame
