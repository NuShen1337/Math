import Theoretical.WeakList.WeakListL2Model
import Theoretical.WeakList.WeakListL1
import Theoretical.Hierarchy.Toda.TodaUniformTwo
import Theoretical.Hierarchy.Toda.TodaGateWriter
import Theoretical.Machines.SAT.RawSATBatch
import Theoretical.Hierarchy.Advice.BatchSATCertificate
import Theoretical.Hierarchy.Advice.UniformSATCheck

open scoped BigOperators

namespace NPOracle.WeakList

open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
  SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding
  TodaExistential.Timed BatchAdvice BitOracleTime H2Lowness H2Closure

/-! ### Part 1: Basic protocol properties and L2 trajectory uniqueness (§A.2.1) -/

theorem replayStateAux_len {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val)) (k : Nat) :
    (M.replayStateAux u r m claim k).length ≤ M.stateCap.eval n := by
  induction k with
  | zero => exact M.initLen n u r m
  | succ k ih =>
    dsimp only [BatchedSATProtocol.replayStateAux]
    split_ifs
    · exact M.stepLen _ _ _ _ _ _ _ ih
    · exact ih

theorem toMultiRoundProtocol_run {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus)
    (pickBit : ∀ n, Fin (fieldBits.eval n)) (O : List Bool → Bool)
    {n : Nat} (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (k : Nat) :
    (M.toMultiRoundProtocol pickBit).run O ⟨n, u, r⟩ k =
      (k, M.canonicalStateAux O u r (modulus n) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [MultiRoundSim.Protocol.run, BatchedSATProtocol.canonicalStateAux]
    rw [ih]
    dsimp only [BatchedSATProtocol.toMultiRoundProtocol]
    split_ifs with hk
    · congr 1; congr 1; funext j; simp
    · rfl

theorem toMultiRoundProtocol_eval {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus)
    (pickBit : ∀ n, Fin (fieldBits.eval n)) (O : List Bool → Bool)
    {n : Nat} (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) :
    (M.toMultiRoundProtocol pickBit).eval O ⟨n, u, r⟩ =
      vectorCode (fieldBits.eval n) (M.canonicalOutput O u r (modulus n)) (pickBit n) := by
  dsimp only [MultiRoundSim.Protocol.eval, BatchedSATProtocol.canonicalOutput]
  rw [toMultiRoundProtocol_run]; rfl

private theorem countBits_eq_card_filter {m : Nat} (t : Transcript m) :
    countBits t = (Finset.univ.filter fun j : Fin m => t j = true).card := by
  rw [countBits, List.sum_ofFn, Finset.card_filter]

private theorem canonical_prefix_agree {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) (O : List Bool → Bool) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val))
    (hcert : M.IsCertified O u r m claim) :
    ∀ k : Nat, k ≤ M.rounds.eval n →
      (∀ i : Fin (M.rounds.eval n), i.val < k → M.claimCounts claim i = M.canonicalCounts O u r m i) →
      M.replayStateAux u r m claim k = M.canonicalStateAux O u r m k ∧
        ∀ i : Fin (M.rounds.eval n), i.val < k → claim i = M.canonicalAnswers O u r m i := by
  intro k; induction k with
  | zero => intro _ _; exact ⟨rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    intro hk hall
    obtain ⟨hst, hans⟩ := ih (Nat.le_of_succ_le hk) fun i hi => hall i (Nat.lt_succ_of_lt hi)
    let ik : Fin (M.rounds.eval n) := ⟨k, hk⟩
    have hsub : (Finset.univ.filter fun j : Fin (M.width n k) => claim ik j = true) ⊆
        (Finset.univ.filter fun j : Fin (M.width n k) => M.canonicalAnswers O u r m ik j = true) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hc := hcert ik j hj.2
      dsimp only [BatchedSATProtocol.replayQuery] at hc
      rwa [hst] at hc
    have hcard_eq : (Finset.univ.filter fun j : Fin (M.width n k) => claim ik j = true).card =
        (Finset.univ.filter fun j : Fin (M.width n k) => M.canonicalAnswers O u r m ik j = true).card := by
      simpa only [BatchedSATProtocol.claimCounts, BatchedSATProtocol.canonicalCounts,
        countBits_eq_card_filter] using hall ik (Nat.lt_succ_self k)
    have hset_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hround : claim ik = M.canonicalAnswers O u r m ik := by
      funext j; apply Bool.eq_iff_iff.mpr
      have := Finset.ext_iff.mp hset_eq j
      simpa using this
    refine ⟨?_, fun i hi => ?_⟩
    · dsimp only [BatchedSATProtocol.replayStateAux, BatchedSATProtocol.canonicalStateAux]
      rw [dite_eq_left (Nat.lt_of_succ_le hk), dite_eq_left (Nat.lt_of_succ_le hk), hst, hround]; rfl
    · by_cases hlt : i.val < k
      · exact hans i hlt
      · have hie : i = ik := Fin.ext (by dsimp only [ik]; omega)
        rwa [hie]

/-- **L2 Trajectory Uniqueness Lemma (`§A.2.1`)**: Every certified transcript has
YES-count vector lexicographically `≤` the canonical YES-count vector `C(u, r)`,
and equality forces the transcript and output to match the canonical execution. -/
theorem l2_trajectory_uniqueness {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) (O : List Bool → Bool) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val))
    (hcert : M.IsCertified O u r m claim) :
    LexLe (M.claimCounts claim) (M.canonicalCounts O u r m) ∧
      (M.claimCounts claim = M.canonicalCounts O u r m →
        claim = M.canonicalAnswers O u r m ∧ M.replayOutput u r m claim = M.canonicalOutput O u r m) := by
  constructor
  · by_cases heq : M.claimCounts claim = M.canonicalCounts O u r m
    · exact .inl heq
    · right
      have hex : ∃ k : Nat, ∃ hk : k < M.rounds.eval n,
          M.claimCounts claim ⟨k, hk⟩ ≠ M.canonicalCounts O u r m ⟨k, hk⟩ := by
        by_contra h; push Not at h; exact heq (funext fun i => h i.val i.isLt)
      classical
      let k0 := Nat.find hex
      obtain ⟨hk0, hne0⟩ := Nat.find_spec hex
      have hmin : ∀ i : Fin (M.rounds.eval n), i.val < k0 →
          M.claimCounts claim i = M.canonicalCounts O u r m i := fun i hi => by
        by_contra hne; exact Nat.find_min hex hi ⟨i.isLt, hne⟩
      obtain ⟨hst, _⟩ := canonical_prefix_agree M O u r m claim hcert k0 (le_of_lt hk0) hmin
      refine ⟨⟨k0, hk0⟩, fun i' hi' => hmin i' hi', ?_⟩
      have hsub : (Finset.univ.filter fun j : Fin (M.width n k0) => claim ⟨k0, hk0⟩ j = true) ⊆
          (Finset.univ.filter fun j : Fin (M.width n k0) => M.canonicalAnswers O u r m ⟨k0, hk0⟩ j = true) := by
        intro j hj; rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hc := hcert ⟨k0, hk0⟩ j hj.2
        dsimp only [BatchedSATProtocol.replayQuery] at hc; rwa [hst] at hc
      have hle : M.claimCounts claim ⟨k0, hk0⟩ ≤ M.canonicalCounts O u r m ⟨k0, hk0⟩ := by
        simpa only [BatchedSATProtocol.claimCounts, BatchedSATProtocol.canonicalCounts,
          countBits_eq_card_filter] using Finset.card_le_card hsub
      exact Nat.lt_of_le_of_ne hle hne0
  · intro heq
    obtain ⟨hst, hans⟩ := canonical_prefix_agree M O u r m claim hcert (M.rounds.eval n) le_rfl
      fun i _ => congrFun heq i
    refine ⟨funext fun i => hans i i.isLt, ?_⟩
    dsimp only [BatchedSATProtocol.replayOutput, BatchedSATProtocol.canonicalOutput]
    rw [hst]

/-! ### Part 2: `NP` membership of `CertExistsLang` and `CertBitLang`, and batch extraction -/

private theorem answerBit_eq_true_iff (q : List Bool) :
    answerBit q = true ↔ CircuitSATGeneratorTM.SAT q := by
  unfold answerBit; exact @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem countBits_lt_eq {W k : Nat} (hk : k ≤ W) :
    countBits (fun j : Fin W => decide (j.val < k)) = k := by
  rw [countBits_eq_card_filter]
  have hset : (Finset.univ.filter fun j : Fin W => decide (j.val < k) = true) =
      (Finset.univ : Finset (Fin k)).image fun i => ⟨i.val, i.isLt.trans_le hk⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image, Fin.ext_iff]
    exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
  rw [hset, Finset.card_image_of_injective _ fun _ _ h => Fin.ext (Fin.mk.inj h),
    Finset.card_univ, Fintype.card_fin]

private theorem encCountVec_length {W R : Nat} (c : Fin R → Fin (W + 1)) :
    (encCountVec W c).length = R * W := by
  simp [encCountVec, encVec, Function.comp_def, Nat.mul_comm]

private theorem encCountVec_writer {A : Type} {s : A → List Bool} {W R : A → Nat}
    (hW : Counts s W) (hR : Counts s R) {c : ∀ a, Fin (R a) → Fin (W a + 1)}
    (hc : Counts (rowInput s R) (fun z => (c z.1 z.2).val)) :
    Writes s (fun a => encCountVec (W a) (c a)) := by
  refine Writes.encVec_w hR _ ?_
  exact Writes.digits (Counts.row hW R) _ (Counts.lt (Counts.column _ _) (Counts.row hc _))

private theorem certExistsWord_inj {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) {n₁ n₂ : Nat}
    {u₁ u₂} {r₁ r₂} {m₁ m₂} {c₁ c₂}
    (h : certExistsWord M (n := n₁) u₁ r₁ m₁ c₁ = certExistsWord M (n := n₂) u₂ r₂ m₂ c₂) :
    n₁ = n₂ := by
  have hi := congrArg CountAccess.index h
  simp only [certExistsWord, List.append_assoc, CountAccess.index_eq] at hi
  exact hi

private theorem encCountVec_get_eq {W R : Nat} (c : Fin R → Fin (W + 1)) (i : Fin R) :
    ((encCountVec W c).drop (i.val * W)).take W = List.ofFn fun j : Fin W => decide (j.val < (c i).val) :=
  encVec_get_slice W (fun r => List.ofFn fun j : Fin W => decide (j.val < (c r).val)) (fun _ => List.length_ofFn) i

private def l2RunCheck {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) (n : Nat)
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (c : Fin (M.rounds.eval n) → Fin (M.widthBound.eval n + 1))
    (claimFlat : Transcript (M.rounds.eval n * M.widthBound.eval n))
    (asgnFlat : Transcript (M.rounds.eval n * M.widthBound.eval n * M.queryCap.eval n)) : Nat → List Bool × Bool
  | 0 => (M.init n u r m, true)
  | k + 1 =>
    let prev := l2RunCheck M n u r m c claimFlat asgnFlat k
    if hk : k < M.rounds.eval n then
      let i : Fin (M.rounds.eval n) := ⟨k, hk⟩
      let cl : Transcript (M.width n k) := fun j =>
        claimFlat (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n k hk)⟩))
      let cntOk := decide (countBits cl = (c i).val)
      let satOk := (List.finRange (M.width n k)).all fun j =>
        !cl j || (paddedCircuit (M.queryCap.eval n) (M.batchQuery n u r m i prev.1 j)).eval
          (AdaptiveSATBlocks.readTable asgnFlat
            (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n k hk)⟩)))
      (M.step n u r m i prev.1 cl, prev.2 && cntOk && satOk)
    else prev

set_option maxHeartbeats 400000 in
private theorem cert_lang_in_np {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) (wantBit : Bool) :
    InNP (fun w => if wantBit then CertBitLang M w else CertExistsLang M w) := by
  let sP := dim; let hP := fieldBits; let cP := M.coins
  let rP := M.rounds; let wP := M.widthBound; let qP := M.queryCap
  let witP : Polynomial Nat := rP * wP + rP * wP * qP
  let totLen (n : Nat) := sP.eval n * hP.eval n + cP.eval n + hP.eval n + rP.eval n * wP.eval n
  let isValid (w : List Bool) : Bool :=
    let n := CountAccess.index w
    let rest := w.drop (n + 1)
    let hdrOk := decide (n < w.length) && decide (w.take (n + 1) = unary n)
    if wantBit then
      let bIdx := CountAccess.index (rest.drop (totLen n))
      hdrOk && decide (totLen n + bIdx + 1 = rest.length) &&
        decide (bIdx < hP.eval n) && decide (rest.drop (totLen n) = unary bIdx)
    else hdrOk && decide (rest.length = totLen n)
  let mkTranscript {L : Nat} (xs : List Bool) : Transcript L := fun i => xs[i.val]?.getD false
  have mkTranscript_ofFn {L : Nat} (xs : List Bool) (h : xs.length = L) :
      List.ofFn (mkTranscript (L := L) xs) = xs :=
    List.ext_getElem (by simp [h]) fun i hi _ => by
      simp only [List.length_ofFn] at hi
      simp [mkTranscript, List.getElem?_eq_getElem (h ▸ hi)]
  let runCheck := l2RunCheck M
  let test (w : List Bool) (ev : Transcript (witP.eval w.length)) : Bool :=
    if isValid w then
      let n := CountAccess.index w
      let rest := w.drop (n + 1)
      let o1 := sP.eval n * hP.eval n
      let o2 := o1 + cP.eval n
      let o3 := o2 + hP.eval n
      let u := transcriptToFieldVec (sP.eval n) (hP.eval n) (mkTranscript (rest.take o1))
      let r := mkTranscript (L := cP.eval n) ((rest.drop o1).take (cP.eval n))
      let m := transcriptToCoeff (hP.eval n) (mkTranscript ((rest.drop o2).take (hP.eval n)))
      let cRaw := (rest.drop o3).take (rP.eval n * wP.eval n)
      let c := decCountVec (rP.eval n) (wP.eval n) (mkTranscript cRaw)
      let canonOk := decide (encCountVec (wP.eval n) c = cRaw)
      let evL := List.ofFn ev
      let rw := rP.eval n * wP.eval n
      let claimFlat := mkTranscript (L := rw) (evL.take rw)
      let asgnFlat := mkTranscript (L := rw * qP.eval n) ((evL.drop rw).take (rw * qP.eval n))
      let fin := runCheck n u r m c claimFlat asgnFlat (rP.eval n)
      let outOk :=
        if wantBit then
          let bIdx := CountAccess.index (rest.drop (totLen n))
          (encField (M.finish n u r m fin.1))[bIdx]?.getD false
        else true
      canonOk && fin.2 && outOk
    else false
  have hrun_eq (n u r m c claimFlat asgnFlat) :
      let claim : ∀ i : Fin (rP.eval n), Transcript (M.width n i.val) := fun i j =>
        claimFlat (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩))
      ∀ k ≤ rP.eval n,
        (runCheck n u r m c claimFlat asgnFlat k).1 = M.replayStateAux u r m claim k ∧
        ((runCheck n u r m c claimFlat asgnFlat k).2 = true ↔
          ∀ i : Fin (rP.eval n), i.val < k →
            M.claimCounts claim i = (c i).val ∧
            ∀ j : Fin (M.width n i.val), claim i j = true →
              (paddedCircuit (qP.eval n) (M.replayQuery u r m claim i j)).eval
                (AdaptiveSATBlocks.readTable asgnFlat
                  (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩))) = true) := by
    intro claim k; induction k with
    | zero => intro _; exact ⟨rfl, ⟨fun _ _ hi => (Nat.not_lt_zero _ hi).elim, fun _ => rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨hst, hok⟩ := ih (Nat.le_of_succ_le hk)
      have hkl : k < M.rounds.eval n := Nat.lt_of_succ_le hk
      dsimp only [runCheck] at hst hok
      dsimp only [runCheck, l2RunCheck]; rw [dite_eq_left hkl]
      refine ⟨by dsimp only [BatchedSATProtocol.replayStateAux]; rw [dite_eq_left hkl, hst], ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
        true_implies, Bool.or_eq_true, Bool.not_eq_true', hok]
      constructor
      · rintro ⟨⟨hprev, hcnt⟩, hsat⟩ i hi
        by_cases hlt : i.val < k
        · exact hprev i hlt
        · have hie : i = ⟨k, hkl⟩ := Fin.ext (by dsimp only; omega)
          subst hie
          refine ⟨hcnt, fun j hj => ?_⟩
          rcases hsat j with hf | ht
          · dsimp only [claim] at hj; rw [hj] at hf; cases hf
          · dsimp only [BatchedSATProtocol.replayQuery]; rwa [← hst]
      · intro hall
        obtain ⟨hck, hsk⟩ := hall ⟨k, hkl⟩ (Nat.lt_succ_self k)
        refine ⟨⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), hck⟩, fun j => ?_⟩
        cases hj : claim ⟨k, hkl⟩ j
        · exact .inl hj
        · right; have := hsk j hj; dsimp only [BatchedSATProtocol.replayQuery] at this; rwa [hst]
  have hlang : (fun w => if wantBit then CertBitLang M w else CertExistsLang M w) =
      (fun w => ∃ ev : Transcript (witP.eval w.length), test w ev = true) := by
    funext w; apply propext
    have hparse_ok (hval : isValid w = true) :
        let n := CountAccess.index w
        let rest := w.drop (n + 1)
        let o1 := sP.eval n * hP.eval n; let o2 := o1 + cP.eval n; let o3 := o2 + hP.eval n
        let u := transcriptToFieldVec (sP.eval n) (hP.eval n) (mkTranscript (rest.take o1))
        let r := mkTranscript (L := cP.eval n) ((rest.drop o1).take (cP.eval n))
        let m := transcriptToCoeff (hP.eval n) (mkTranscript ((rest.drop o2).take (hP.eval n)))
        let cRaw := (rest.drop o3).take (rP.eval n * wP.eval n)
        n < w.length ∧ w.take (n + 1) = unary n ∧ totLen n ≤ rest.length ∧
        w.take (n + 1 + totLen n) = unary n ++ encFieldVec u ++ List.ofFn r ++ encField m ++ cRaw := by
      dsimp only [isValid] at hval
      have hhdr : CountAccess.index w < w.length ∧ w.take (CountAccess.index w + 1) = unary (CountAccess.index w) := by
        cases wantBit <;> simp only [Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true] at hval <;>
          tauto
      have htot_le : totLen (CountAccess.index w) ≤ (w.drop (CountAccess.index w + 1)).length := by
        cases wantBit <;> simp only [Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true] at hval <;> omega
      refine ⟨hhdr.1, hhdr.2, htot_le, ?_⟩
      let n := CountAccess.index w; let rest := w.drop (n + 1)
      let o1 := sP.eval n * hP.eval n; let o2 := o1 + cP.eval n; let o3 := o2 + hP.eval n
      rw [transcriptToFieldVec_eq, encField_transcriptToCoeff,
        mkTranscript_ofFn (rest.take o1) (by simp only [List.length_take]; dsimp only [rest, n, totLen, o1] at htot_le ⊢; omega),
        mkTranscript_ofFn ((rest.drop o1).take (cP.eval n)) (by simp only [List.length_take, List.length_drop]; dsimp only [rest, n, totLen, o1] at htot_le ⊢; omega),
        mkTranscript_ofFn ((rest.drop o2).take (hP.eval n)) (by simp only [List.length_take, List.length_drop]; dsimp only [rest, n, totLen, o1, o2] at htot_le ⊢; omega)]
      have hspl : ∀ (xs : List Bool) (a b : Nat), xs.take (a + b) = xs.take a ++ (xs.drop a).take b := by
        intro xs a; induction a generalizing xs with
        | zero => intro b; simp
        | succ a ih => intro b; cases xs with
          | nil => simp
          | cons x xs => rw [Nat.succ_add, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, ih, List.cons_append]
      rw [show n + 1 + totLen n = (n + 1) + totLen n from rfl, hspl w (n + 1) (totLen n), hhdr.2,
        show totLen n = o3 + rP.eval n * wP.eval n from rfl, hspl rest o3 _,
        show o3 = o2 + hP.eval n from rfl, hspl rest o2 _,
        show o2 = o1 + cP.eval n from rfl, hspl rest o1 _]
      simp only [List.append_assoc, rest, n, o1]
    constructor
    · intro hL
      have hmk_wit (n : Nat) (hn_le : n ≤ w.length)
          (u : Fin (sP.eval n) → Coefficients (hP.eval n)) (r : Transcript (cP.eval n))
          (m : Coefficients (hP.eval n)) (claim : ∀ i : Fin (rP.eval n), Transcript (M.width n i.val))
          (hcert : M.IsCertified answerBit u r m claim) :
          ∃ ev : Transcript (witP.eval w.length),
            let evL := List.ofFn ev; let rw := rP.eval n * wP.eval n
            let cf := mkTranscript (L := rw) (evL.take rw)
            let af := mkTranscript (L := rw * qP.eval n) ((evL.drop rw).take (rw * qP.eval n))
            (∀ (i : Fin (rP.eval n)) (j : Fin (M.width n i.val)),
              cf (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩)) = claim i j) ∧
            (∀ (i : Fin (rP.eval n)) (j : Fin (M.width n i.val)), claim i j = true →
              (paddedCircuit (qP.eval n) (M.replayQuery u r m claim i j)).eval
                (AdaptiveSATBlocks.readTable af (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩))) = true) := by
        have hsat_w (p : Fin (rP.eval n) × Fin (wP.eval n)) :
            ∃ asgn : Transcript (qP.eval n),
              ∀ (hj : p.2.val < M.width n p.1.val), claim p.1 ⟨p.2.val, hj⟩ = true →
                (paddedCircuit (qP.eval n) (M.replayQuery u r m claim p.1 ⟨p.2.val, hj⟩)).eval asgn = true := by
          by_cases hj : p.2.val < M.width n p.1.val
          · by_cases hc : claim p.1 ⟨p.2.val, hj⟩ = true
            · have ha := hcert p.1 ⟨p.2.val, hj⟩ hc
              dsimp only [BatchedSATProtocol.replayQuery] at ha ⊢
              rw [← padded_circuit_sat_bit (qP.eval n) _ (M.queryLen _ _ _ _ _ _ _), circuit_sat_bit_true] at ha
              obtain ⟨asgn, has⟩ := ha
              exact ⟨asgn, fun _ _ => has⟩
            · exact ⟨fun _ => false, fun _ h => (hc h).elim⟩
          · exact ⟨fun _ => false, fun h => (hj h).elim⟩
        choose asgnTab hasgnTab using hsat_w
        let clFlat : Transcript (rP.eval n * wP.eval n) := fun p =>
          let ij := finProdFinEquiv.symm p
          if hj : ij.2.val < M.width n ij.1.val then claim ij.1 ⟨ij.2.val, hj⟩ else false
        let asFlat : Transcript (rP.eval n * wP.eval n * qP.eval n) :=
          (readTableEquiv _ _).symm fun p => asgnTab (finProdFinEquiv.symm p)
        have hle_wit : rP.eval n * wP.eval n + rP.eval n * wP.eval n * qP.eval n ≤ witP.eval w.length := by
          have := nat_polynomial_eval_monotone witP hn_le
          simpa [witP] using this
        let ev : Transcript (witP.eval w.length) := fun i =>
          if h1 : i.val < rP.eval n * wP.eval n then clFlat ⟨i.val, h1⟩
          else if h2 : i.val < rP.eval n * wP.eval n + rP.eval n * wP.eval n * qP.eval n then
            asFlat ⟨i.val - rP.eval n * wP.eval n, by omega⟩
          else false
        have hcf : mkTranscript (L := rP.eval n * wP.eval n) ((List.ofFn ev).take (rP.eval n * wP.eval n)) = clFlat := by
          funext p; simp [mkTranscript, ev, p.isLt, p.isLt.trans_le (Nat.le_trans (Nat.le_add_right _ _) hle_wit)]
        have haf : mkTranscript (L := rP.eval n * wP.eval n * qP.eval n)
            (((List.ofFn ev).drop (rP.eval n * wP.eval n)).take (rP.eval n * wP.eval n * qP.eval n)) = asFlat := by
          funext p
          have hlt1 : ¬ (rP.eval n * wP.eval n + p.val < rP.eval n * wP.eval n) := by omega
          have hlt2 : rP.eval n * wP.eval n + p.val < rP.eval n * wP.eval n + rP.eval n * wP.eval n * qP.eval n := by omega
          simp [mkTranscript, ev, hlt1, hlt2, hlt2.trans_le hle_wit, p.isLt]
        refine ⟨ev, ?_, ?_⟩
        · intro i j; rw [hcf]; dsimp only [clFlat]; rw [Equiv.symm_apply_apply]; exact dite_eq_left j.isLt
        · intro i j hj; rw [haf]
          have hrt : AdaptiveSATBlocks.readTable asFlat (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩)) =
              asgnTab (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩) := by
            dsimp only [asFlat]
            exact (congrFun ((readTableEquiv _ _).apply_symm_apply _) _).trans
              (congrArg asgnTab (Equiv.symm_apply_apply _ _))
          rw [hrt]; exact hasgnTab (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩) j.isLt hj
      have hslice_base {n : Nat} {u r m c tail} (hw : w = certExistsWord M (n := n) u r m c ++ tail) :
          let rest := w.drop (n + 1)
          let o1 := sP.eval n * hP.eval n; let o2 := o1 + cP.eval n; let o3 := o2 + hP.eval n
          CountAccess.index w = n ∧ n < w.length ∧ w.take (n + 1) = unary n ∧
          transcriptToFieldVec (sP.eval n) (hP.eval n) (mkTranscript (rest.take o1)) = u ∧
          mkTranscript (L := cP.eval n) ((rest.drop o1).take (cP.eval n)) = r ∧
          transcriptToCoeff (hP.eval n) (mkTranscript ((rest.drop o2).take (hP.eval n))) = m ∧
          (rest.drop o3).take (rP.eval n * wP.eval n) = encCountVec (wP.eval n) c ∧
          decCountVec (rP.eval n) (wP.eval n) (mkTranscript ((rest.drop o3).take (rP.eval n * wP.eval n))) = c ∧
          rest.drop (totLen n) = tail := by
        have hidx : CountAccess.index w = n := by
          rw [hw]; simp [certExistsWord, List.append_assoc, CountAccess.index_eq]
        have hlt : n < w.length := by rw [hw]; simp [certExistsWord, unary_length]; omega
        have htk : w.take (n + 1) = unary n := by
          rw [hw]; simp [certExistsWord, List.append_assoc, List.take_left' (unary_length n)]
        have hrest : w.drop (n + 1) = encFieldVec u ++ List.ofFn r ++ encField m ++ encCountVec (wP.eval n) c ++ tail := by
          rw [hw]; simp [certExistsWord, wP, List.append_assoc, List.drop_left' (unary_length n)]
        have hl1 : (encFieldVec u).length = sP.eval n * hP.eval n := encFieldVec_length u
        have hl2 : (List.ofFn r).length = cP.eval n := List.length_ofFn
        have hl3 : (encField m).length = hP.eval n := encField_length m
        have hl4 : (encCountVec (wP.eval n) c).length = rP.eval n * wP.eval n := encCountVec_length c
        have hs1 : (w.drop (n + 1)).take (sP.eval n * hP.eval n) = encFieldVec u := by
          rw [hrest, List.append_assoc, List.append_assoc, List.append_assoc]; exact List.take_left' hl1
        have hs2 : ((w.drop (n + 1)).drop (sP.eval n * hP.eval n)).take (cP.eval n) = List.ofFn r := by
          rw [hrest, List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' hl1, List.take_left' hl2]
        have hs3 : ((w.drop (n + 1)).drop (sP.eval n * hP.eval n + cP.eval n)).take (hP.eval n) = encField m := by
          rw [hrest, ← List.drop_drop, List.append_assoc, List.append_assoc, List.append_assoc,
            List.drop_left' hl1, List.drop_left' hl2, List.take_left' hl3]
        have hs4 : ((w.drop (n + 1)).drop (sP.eval n * hP.eval n + cP.eval n + hP.eval n)).take (rP.eval n * wP.eval n) = encCountVec (wP.eval n) c := by
          rw [hrest, ← List.drop_drop, ← List.drop_drop, List.append_assoc, List.append_assoc, List.append_assoc,
            List.drop_left' hl1, List.drop_left' hl2, List.drop_left' hl3, List.take_left' hl4]
        have hs5 : (w.drop (n + 1)).drop (totLen n) = tail := by
          dsimp only [totLen]
          rw [hrest, ← List.drop_drop, ← List.drop_drop, ← List.drop_drop, List.append_assoc, List.append_assoc,
            List.append_assoc, List.drop_left' hl1, List.drop_left' hl2, List.drop_left' hl3, List.drop_left' hl4]
        have hu_eq : transcriptToFieldVec (sP.eval n) (hP.eval n) (mkTranscript (encFieldVec u)) = u := by
          funext i; apply (vectorCode _).injective
          have h1 := encField_transcriptToCoeff (transcriptToFieldVec (sP.eval n) (hP.eval n) (mkTranscript (encFieldVec u)) i |> coeffToTranscript _)
          have h2 := transcriptToFieldVec_eq (s := sP.eval n) (h := hP.eval n) (mkTranscript (encFieldVec u))
          rw [mkTranscript_ofFn (encFieldVec u) hl1] at h2
          funext j
          have h3 := congrArg (fun l : List Bool => l[i.val * hP.eval n + j.val]?) h2
          have hsl : ∀ v : Fin (sP.eval n) → Coefficients (hP.eval n),
              (encFieldVec v)[i.val * hP.eval n + j.val]? = some (vectorCode _ (v i) j) := fun v => by
            have := congrArg (fun l : List Bool => l[j.val]?) (encVec_get_slice (hP.eval n) (fun k => encField (v k)) (fun _ => encField_length _) i)
            rw [List.getElem?_take_of_lt j.isLt, List.getElem?_drop] at this
            simpa [encFieldVec, encField, Uniform.coeffs] using this
          rw [hsl, hsl] at h3; exact Option.some.inj h3
        have hr_eq : mkTranscript (L := cP.eval n) (List.ofFn r) = r := funext fun i => by simp [mkTranscript, cP, i.isLt]
        have hm_eq : transcriptToCoeff (hP.eval n) (mkTranscript (encField m)) = m := by
          apply (vectorCode _).injective; funext i; simp [transcriptToCoeff, mkTranscript, encField, Uniform.coeffs, hP]
        have hc_eq : decCountVec (rP.eval n) (wP.eval n) (mkTranscript (encCountVec (wP.eval n) c)) = c := by
          funext i; apply Fin.ext; dsimp only [decCountVec]
          have hrt : AdaptiveSATBlocks.readTable (m := rP.eval n) (n := wP.eval n)
              (mkTranscript (encCountVec (wP.eval n) c)) i = fun j => decide (j.val < (c i).val) := by
            funext j
            have := congrArg (fun l : List Bool => l[j.val]?) (encCountVec_get_eq c i)
            rw [List.getElem?_take_of_lt j.isLt, List.getElem?_drop] at this
            simp only [AdaptiveSATBlocks.readTable, mkTranscript, finProdFinEquiv, Nat.mul_comm]
            simpa [j.isLt, wP, Nat.mul_comm, Nat.add_comm] using congrArg (fun o => o.getD false) this
          rw [hrt, countBits_lt_eq (Nat.le_of_lt_succ (c i).isLt)]
        refine ⟨hidx, hlt, htk, hs1 ▸ hu_eq, hs2 ▸ hr_eq, hs3 ▸ hm_eq, hs4, hs4 ▸ hc_eq, hs5⟩
      have htest_at (n : Nat) (u : Fin (sP.eval n) → Coefficients (hP.eval n))
          (r : Transcript (cP.eval n)) (m : Coefficients (hP.eval n))
          (c : Fin (rP.eval n) → Fin (wP.eval n + 1)) (ev : Transcript (witP.eval w.length))
          (hidx : CountAccess.index w = n) (hval : isValid w = true)
          (hu : transcriptToFieldVec (sP.eval n) (hP.eval n) (mkTranscript ((w.drop (n + 1)).take (sP.eval n * hP.eval n))) = u)
          (hr : mkTranscript (L := cP.eval n) (((w.drop (n + 1)).drop (sP.eval n * hP.eval n)).take (cP.eval n)) = r)
          (hm : transcriptToCoeff (hP.eval n) (mkTranscript (((w.drop (n + 1)).drop (sP.eval n * hP.eval n + cP.eval n)).take (hP.eval n))) = m)
          (hcr : ((w.drop (n + 1)).drop (sP.eval n * hP.eval n + cP.eval n + hP.eval n)).take (rP.eval n * wP.eval n) = encCountVec (wP.eval n) c)
          (hc : decCountVec (rP.eval n) (wP.eval n) (mkTranscript (((w.drop (n + 1)).drop (sP.eval n * hP.eval n + cP.eval n + hP.eval n)).take (rP.eval n * wP.eval n))) = c) :
          let cf := mkTranscript (L := rP.eval n * wP.eval n) ((List.ofFn ev).take (rP.eval n * wP.eval n))
          let af := mkTranscript (L := rP.eval n * wP.eval n * qP.eval n)
            (((List.ofFn ev).drop (rP.eval n * wP.eval n)).take (rP.eval n * wP.eval n * qP.eval n))
          test w ev = ((runCheck n u r m c cf af (rP.eval n)).2 &&
            if wantBit then (encField (M.finish n u r m (runCheck n u r m c cf af (rP.eval n)).1))[CountAccess.index ((w.drop (n + 1)).drop (totLen n))]?.getD false else true) := by
        dsimp only [test]; rw [ite_eq_left hval]
        let f (k : Nat) : Bool :=
          let rest := w.drop (k + 1)
          let o1 := sP.eval k * hP.eval k; let o2 := o1 + cP.eval k; let o3 := o2 + hP.eval k
          let uk := transcriptToFieldVec (sP.eval k) (hP.eval k) (mkTranscript (rest.take o1))
          let rk := mkTranscript (L := cP.eval k) ((rest.drop o1).take (cP.eval k))
          let mk := transcriptToCoeff (hP.eval k) (mkTranscript ((rest.drop o2).take (hP.eval k)))
          let cRaw := (rest.drop o3).take (rP.eval k * wP.eval k)
          let ck := decCountVec (rP.eval k) (wP.eval k) (mkTranscript cRaw)
          let evL := List.ofFn ev; let rw := rP.eval k * wP.eval k
          let fin := runCheck k uk rk mk ck (mkTranscript (evL.take rw)) (mkTranscript ((evL.drop rw).take (rw * qP.eval k))) (rP.eval k)
          decide (encCountVec (wP.eval k) ck = cRaw) && fin.2 &&
            if wantBit then (encField (M.finish k uk rk mk fin.1))[CountAccess.index (rest.drop (totLen k))]?.getD false else true
        change f (CountAccess.index w) = _
        rw [hidx]; dsimp only [f]; rw [hu, hr, hm, hc, hcr]; simp only [decide_true, Bool.true_and]
      cases wantBit
      · simp only [Bool.false_eq_true, ↓reduceIte] at hL htest_at
        obtain ⟨n, u, r, m, c, claim, hw, hcert, hcnt⟩ := hL
        obtain ⟨hidx, hlt, htk, hu, hr, hm, hcr, hc, htl⟩ := hslice_base (tail := []) (by simpa using hw)
        have hval : isValid w = true := by
          simp only [isValid, hidx, hlt, htk, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq]
          have hlen_w : w.length = n + 1 + totLen n := by
            rw [hw]; simp [certExistsWord, totLen, sP, hP, cP, rP, wP, unary_length, encFieldVec_length, encField_length, encCountVec_length]; omega
          simp only [List.length_drop]; omega
        obtain ⟨ev, hcf, haf⟩ := hmk_wit n (le_of_lt hlt) u r m claim hcert
        refine ⟨ev, ?_⟩
        rw [htest_at n u r m c ev hidx hval hu hr hm hcr hc, Bool.and_true]
        let cf := mkTranscript (L := rP.eval n * wP.eval n) ((List.ofFn ev).take (rP.eval n * wP.eval n))
        let af := mkTranscript (L := rP.eval n * wP.eval n * qP.eval n)
          (((List.ofFn ev).drop (rP.eval n * wP.eval n)).take (rP.eval n * wP.eval n * qP.eval n))
        have hre := hrun_eq n u r m c cf af (rP.eval n) le_rfl
        have hcl_eq : (fun (i : Fin (rP.eval n)) (j : Fin (M.width n i.val)) =>
            cf (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩))) = claim :=
          funext fun i => funext fun j => hcf i j
        rw [hre.2]; simp only [hcl_eq]; exact fun i _ => ⟨hcnt i, fun j hj => haf i j ((hcf i j).symm.trans hj)⟩
      · simp only [↓reduceIte] at hL htest_at
        obtain ⟨n, u, r, m, c, bitIdx, claim, hw, hcert, hcnt, hbit⟩ := hL
        obtain ⟨hidx, hlt, htk, hu, hr, hm, hcr, hc, htl⟩ := hslice_base (tail := unary bitIdx.val) hw
        have hidx_b : CountAccess.index (unary bitIdx.val) = bitIdx.val := by
          have := CountAccess.index_eq (i := bitIdx.val) (w := [])
          simpa only [List.append_nil] using this
        have hval : isValid w = true := by
          have hlen_w : w.length = n + 1 + (totLen n + bitIdx.val + 1) := by
            rw [hw]; simp [certBitWord, certExistsWord, totLen, sP, hP, cP, rP, wP, unary_length, encFieldVec_length, encField_length, encCountVec_length]; omega
          have hbl : bitIdx.val < hP.eval n := bitIdx.isLt
          have hdl : totLen n + bitIdx.val + 1 = (w.drop (n + 1)).length := by
            rw [List.length_drop, hlen_w]; omega
          dsimp only [isValid]
          rw [hidx, htl, hidx_b]
          simp only [hlt, htk, hdl, hbl, decide_true, Bool.and_self, ↓reduceIte]
        obtain ⟨ev, hcf, haf⟩ := hmk_wit n (le_of_lt hlt) u r m claim hcert
        refine ⟨ev, ?_⟩
        rw [htest_at n u r m c ev hidx hval hu hr hm hcr hc, htl, hidx_b, Bool.and_eq_true]
        let cf := mkTranscript (L := rP.eval n * wP.eval n) ((List.ofFn ev).take (rP.eval n * wP.eval n))
        let af := mkTranscript (L := rP.eval n * wP.eval n * qP.eval n)
          (((List.ofFn ev).drop (rP.eval n * wP.eval n)).take (rP.eval n * wP.eval n * qP.eval n))
        have hre := hrun_eq n u r m c cf af (rP.eval n) le_rfl
        have hcl_eq : (fun (i : Fin (rP.eval n)) (j : Fin (M.width n i.val)) =>
            cf (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩))) = claim :=
          funext fun i => funext fun j => hcf i j
        refine ⟨(hre.2.mpr (by simp only [hcl_eq]; exact fun i _ => ⟨hcnt i, fun j hj => haf i j ((hcf i j).symm.trans hj)⟩)), ?_⟩
        rw [hre.1, hcl_eq]
        change (List.ofFn (vectorCode (hP.eval n) (M.replayOutput u r m claim)))[bitIdx.val]?.getD false = true
        simpa [hP, bitIdx.isLt] using hbit
    · rintro ⟨ev, hev⟩
      by_cases hval : isValid w = true
      · simp only [test, hval, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hev
        obtain ⟨⟨hcanon, hfin⟩, hout⟩ := hev
        obtain ⟨hlt, htk, htot_le, hpref⟩ := hparse_ok hval
        let n := CountAccess.index w; let rest := w.drop (n + 1)
        let o1 := sP.eval n * hP.eval n; let o2 := o1 + cP.eval n; let o3 := o2 + hP.eval n
        let u := transcriptToFieldVec (sP.eval n) (hP.eval n) (mkTranscript (rest.take o1))
        let r := mkTranscript (L := cP.eval n) ((rest.drop o1).take (cP.eval n))
        let m := transcriptToCoeff (hP.eval n) (mkTranscript ((rest.drop o2).take (hP.eval n)))
        let c := decCountVec (rP.eval n) (wP.eval n) (mkTranscript ((rest.drop o3).take (rP.eval n * wP.eval n)))
        let cf := mkTranscript (L := rP.eval n * wP.eval n) ((List.ofFn ev).take (rP.eval n * wP.eval n))
        let af := mkTranscript (L := rP.eval n * wP.eval n * qP.eval n)
          (((List.ofFn ev).drop (rP.eval n * wP.eval n)).take (rP.eval n * wP.eval n * qP.eval n))
        let claim : ∀ i : Fin (rP.eval n), Transcript (M.width n i.val) := fun i j =>
          cf (finProdFinEquiv (i, ⟨j.val, j.isLt.trans_le (M.widthLe n i.val i.isLt)⟩))
        have hre := hrun_eq n u r m c cf af (rP.eval n) le_rfl
        have hall := hre.2.mp hfin
        have hcert : M.IsCertified answerBit u r m claim := fun i j hj => by
          dsimp only [BatchedSATProtocol.replayQuery]
          rw [← padded_circuit_sat_bit (qP.eval n) _ (M.queryLen _ _ _ _ _ _ _), circuit_sat_bit_true]
          exact ⟨_, (hall i i.isLt).2 j hj⟩
        have hcnt : ∀ i, M.claimCounts claim i = (c i).val := fun i => (hall i i.isLt).1
        cases hwb : wantBit
        · simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢
          have hrlen : rest.length = totLen n := by
            simp only [isValid, hwb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
            exact hval.2
          have hw_eq : w = certExistsWord M u r m c := by
            have hwl : w.length = n + 1 + totLen n := by simp only [rest, List.length_drop] at hrlen; omega
            rw [← List.take_length (l := w), hwl, hpref, ← hcanon]; rfl
          exact ⟨n, u, r, m, c, claim, hw_eq, hcert, hcnt⟩
        · simp only [hwb, ↓reduceIte] at hval hout ⊢
          simp only [isValid, hwb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
          let bIdx := CountAccess.index (rest.drop (totLen n))
          have hblt : bIdx < hP.eval n := hval.1.2
          have hbun : rest.drop (totLen n) = unary bIdx := hval.2
          have hw_eq : w = certBitWord M u r m c ⟨bIdx, hblt⟩ := by
            have hd : w.drop (n + 1 + totLen n) = unary bIdx := by
              rw [show w.drop (n + 1 + totLen n) = (w.drop (n + 1)).drop (totLen n) from by simp [List.drop_drop]]; exact hbun
            rw [← List.take_append_drop (n + 1 + totLen n) w, hpref, ← hcanon, hd]; rfl
          refine ⟨n, u, r, m, c, ⟨bIdx, hblt⟩, claim, hw_eq, hcert, hcnt, ?_⟩
          rw [hre.1] at hout
          change (List.ofFn (vectorCode (hP.eval n) (M.replayOutput u r m claim)))[bIdx]?.getD false = true at hout
          simpa [hblt] using hout
      · simp [test, hval] at hev
  rw [hlang]
  refine UniformTwo.np_of_tests witP test ?_
  let Dom := Σ w : List Bool, Transcript (witP.eval w.length)
  let src (a : Dom) := beforeInput a.1 a.2
  obtain ⟨hw, hev⟩ := read_frame (s := src) (w := fun a => a.1) (r := fun a => List.ofFn a.2) (Writes.input src)
  have hn : Counts src (fun a => CountAccess.index a.1) := (CountAccess.read hw).1
  have hn1 := Counts.add hn (Counts.constant src 1)
  have hrest := hw.drop hn1
  have hs := Counts.eval hn sP; have hh := Counts.eval hn hP; have hc := Counts.eval hn cP
  have hr := Counts.eval hn rP; have hwb := Counts.eval hn wP; have hq := Counts.eval hn qP
  have hsh := Counts.mul hs hh; have hrw := Counts.mul hr hwb
  have ho2 := Counts.add hsh hc; have ho3 := Counts.add ho2 hh; have htot := Counts.add ho3 hrw
  have hhdr := Tests.and (Counts.lt hn hw.length) ((hw.take hn1).equalWord hn.unary)
  have hvalid : Tests src (fun a => isValid a.1) := by
    cases wantBit
    · exact (Tests.and hhdr (Counts.equal hrest.length htot)).same fun _ => rfl
    · have htl := hrest.drop htot
      have hb := (CountAccess.read htl).1
      exact (Tests.and (Tests.and (Tests.and hhdr
        (Counts.equal (Counts.add (Counts.add htot hb) (Counts.constant src 1)) hrest.length))
        (Counts.lt hb hh)) (htl.equalWord hb.unary)).same fun _ => rfl
  refine Writes.decideCases (hvalid.same fun a => by cases isValid a.1 <;> rfl) ?_
    (Writes.fixed _ [false] |>.eq fun u : {a : Dom // ¬ isValid a.1 = true} => by
      simp [test, Bool.eq_false_iff.mpr u.2])
  let U := {a : Dom // isValid a.1 = true}
  have rhn : Counts (fun u : U => src u.1) (fun u => CountAccess.index u.1.1) := Writes.reindex hn (Subtype.val : U → Dom)
  have rhrest : Writes (fun u : U => src u.1) (fun u => u.1.1.drop (CountAccess.index u.1.1 + 1)) := Writes.reindex hrest (Subtype.val : U → Dom)
  have rhev : Writes (fun u : U => src u.1) (fun u => List.ofFn u.1.2) := Writes.reindex hev (Subtype.val : U → Dom)
  have rhs := Counts.eval rhn sP; have rhh := Counts.eval rhn hP; have rhc := Counts.eval rhn cP
  have rhr := Counts.eval rhn rP; have rhw := Counts.eval rhn wP; have rhq := Counts.eval rhn qP
  have rhsh := Counts.mul rhs rhh; have rhrw := Counts.mul rhr rhw
  have rho2 := Counts.add rhsh rhc; have rho3 := Counts.add rho2 rhh; have rhtot := Counts.add rho3 rhrw
  have htot_le (u : U) : totLen (CountAccess.index u.1.1) ≤ (u.1.1.drop (CountAccess.index u.1.1 + 1)).length := by
    have hv := u.2; dsimp only [isValid] at hv
    cases wantBit <;> simp only [Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true] at hv <;> omega
  let nu (u : U) := CountAccess.index u.1.1
  let ru (u : U) := u.1.1.drop (nu u + 1)
  let uVal (u : U) := transcriptToFieldVec (sP.eval (nu u)) (hP.eval (nu u))
    (mkTranscript ((ru u).take (sP.eval (nu u) * hP.eval (nu u))))
  let rVal (u : U) := mkTranscript (L := cP.eval (nu u))
    (((ru u).drop (sP.eval (nu u) * hP.eval (nu u))).take (cP.eval (nu u)))
  let mVal (u : U) := transcriptToCoeff (hP.eval (nu u))
    (mkTranscript (((ru u).drop (sP.eval (nu u) * hP.eval (nu u) + cP.eval (nu u))).take (hP.eval (nu u))))
  let cVal (u : U) := decCountVec (rP.eval (nu u)) (wP.eval (nu u))
    (mkTranscript (((ru u).drop (sP.eval (nu u) * hP.eval (nu u) + cP.eval (nu u) + hP.eval (nu u))).take (rP.eval (nu u) * wP.eval (nu u))))
  let cfVal (u : U) := mkTranscript (L := rP.eval (nu u) * wP.eval (nu u))
    ((List.ofFn u.1.2).take (rP.eval (nu u) * wP.eval (nu u)))
  let afVal (u : U) := mkTranscript (L := rP.eval (nu u) * wP.eval (nu u) * qP.eval (nu u))
    (((List.ofFn u.1.2).drop (rP.eval (nu u) * wP.eval (nu u))).take (rP.eval (nu u) * wP.eval (nu u) * qP.eval (nu u)))
  have huW : Writes (fun u : U => src u.1) (fun u => encFieldVec (uVal u)) := (rhrest.take rhsh).eq fun u => by
    dsimp only [uVal, ru, nu]
    rw [transcriptToFieldVec_eq, mkTranscript_ofFn _ (by
      rw [List.length_take]; have := htot_le u; dsimp only [totLen] at this; omega)]
  have hrW : Writes (fun u : U => src u.1) (fun u => List.ofFn (rVal u)) := ((rhrest.drop rhsh).take rhc).eq fun u => by
    dsimp only [rVal, ru, nu]
    rw [mkTranscript_ofFn _ (by
      rw [List.length_take, List.length_drop]; have := htot_le u; dsimp only [totLen] at this; omega)]
  have hmW : Writes (fun u : U => src u.1) (fun u => encField (mVal u)) := ((rhrest.drop rho2).take rhh).eq fun u => by
    dsimp only [mVal, ru, nu]
    rw [encField_transcriptToCoeff, mkTranscript_ofFn _ (by
      rw [List.length_take, List.length_drop]; have := htot_le u; dsimp only [totLen] at this; omega)]
  have hcRawW := (rhrest.drop rho3).take rhrw
  have hcBitsW : Writes (fun u : U => src u.1) (fun u => List.ofFn (mkTranscript (L := rP.eval (nu u) * wP.eval (nu u))
      (((ru u).drop (sP.eval (nu u) * hP.eval (nu u) + cP.eval (nu u) + hP.eval (nu u))).take (rP.eval (nu u) * wP.eval (nu u))))) :=
    hcRawW.eq fun u => by
      dsimp only [ru, nu]
      rw [mkTranscript_ofFn _ (by
        rw [List.length_take, List.length_drop]; have := htot_le u; dsimp only [totLen] at this; omega)]
  let rrU (u : U) := rP.eval (nu u)
  let rwU (z : Rows rrU) := wP.eval (nu z.1)
  have hcCnt : Counts (rowInput (fun u : U => src u.1) rrU) (fun z => (cVal z.1 z.2).val) :=
    Counts.bits (Counts.row rhw rrU) _ (Tests.digit ((readTable_writer (Counts.row rhw rrU) (hcBitsW.row rrU) (fun z => z.2) (Counts.column (fun u : U => src u.1) rrU)).row rwU) (fun w => w.2) (Counts.column _ rwU))
  have hcanonW := (encCountVec_writer rhw rhr (c := cVal) hcCnt).equalWord hcRawW
  have hn_lt (u : U) : nu u < u.1.1.length := by
    have hv := u.2; dsimp only [isValid, nu] at hv ⊢
    cases wantBit <;> simp only [Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true] at hv <;> tauto
  have hwit_le (u : U) : rP.eval (nu u) * wP.eval (nu u) +
      rP.eval (nu u) * wP.eval (nu u) * qP.eval (nu u) ≤ witP.eval u.1.1.length := by
    simpa [witP] using nat_polynomial_eval_monotone witP (le_of_lt (hn_lt u))
  have hclFW : Writes (fun u : U => src u.1) (fun u => List.ofFn (cfVal u)) := (rhev.take rhrw).eq fun u => by
    dsimp only [cfVal, nu]
    rw [mkTranscript_ofFn _ (by
      rw [List.length_take, List.length_ofFn]; have := hwit_le u; dsimp only [nu] at this; omega)]
  have hasFW : Writes (fun u : U => src u.1) (fun u => List.ofFn (afVal u)) := ((rhev.drop rhrw).take (Counts.mul rhrw rhq)).eq fun u => by
    dsimp only [afVal, nu]
    rw [mkTranscript_ofFn _ (by
      rw [List.length_take, List.length_drop, List.length_ofFn]; have := hwit_le u; dsimp only [nu] at this; omega)]
  let stEnc (u : U) (k : Nat) :=
    let p := runCheck (nu u) (uVal u) (rVal u) (mVal u) (cVal u) (cfVal u) (afVal u) k
    frame p.1 [p.2]
  have hst_len (u : U) (k : Nat) : (runCheck (nu u) (uVal u) (rVal u) (mVal u) (cVal u) (cfVal u) (afVal u) k).1.length ≤ M.stateCap.eval (nu u) := by
    induction k with
    | zero => exact M.initLen _ _ _ _
    | succ k ih =>
      dsimp only [runCheck, l2RunCheck]
      split_ifs
      · exact M.stepLen _ _ _ _ _ _ _ ih
      · exact ih
  have hinit := (M.initClocked.pull (fun u : U => ⟨nu u, uVal u, rVal u, mVal u⟩)
    (rhn.unary.pair (huW.pair (hrW.pair hmW)))).pair (Writes.fixed _ [true])
  have hstCap := Counts.add (Counts.mul (Counts.constant (fun u : U => src u.1) 2) (Counts.eval rhn M.stateCap)) (Counts.constant _ 2)
  have hiter : Writes (fun u : U => src u.1) (fun u => stEnc u (rrU u)) := by
    refine Writes.boundedSteps (n := rrU) rhr hstCap stEnc hinit ?_ fun u k _ => by
      simp only [stEnc, frame, List.length_append, unary_length, List.length_singleton]
      have := hst_len u k; dsimp only [nu] at this ⊢; omega
    intro us hu idx cur
    obtain ⟨hstW, hokW⟩ := read_frame (s := us)
      (w := fun z : Rows rrU => (runCheck (nu z.1) (uVal z.1) (rVal z.1) (mVal z.1) (cVal z.1) (cfVal z.1) (afVal z.1) z.2.val).1)
      (r := fun z : Rows rrU => [(runCheck (nu z.1) (uVal z.1) (rVal z.1) (mVal z.1) (cVal z.1) (cfVal z.1) (afVal z.1) z.2.val).2]) cur
    have hokT : Tests us (fun z : Rows rrU => (runCheck (nu z.1) (uVal z.1) (rVal z.1) (mVal z.1) (cVal z.1) (cfVal z.1) (afVal z.1) z.2.val).2) := hokW
    have pn : Counts us (fun z : Rows rrU => nu z.1) := Counts.pull rhn Sigma.fst hu
    have pw : Counts us (fun z : Rows rrU => wP.eval (nu z.1)) := Counts.pull rhw Sigma.fst hu
    have pq : Counts us (fun z : Rows rrU => qP.eval (nu z.1)) := Counts.pull rhq Sigma.fst hu
    let wkFn (z : Rows rrU) := M.width (nu z.1) z.2.val
    have pwk : Counts us wkFn := M.widthClocked.pull (fun z : Rows rrU => (nu z.1, z.2.val)) (pn.unary.pair idx.unary)
    have pu := huW.pull Sigma.fst hu; have pr := hrW.pull Sigma.fst hu; have pm := hmW.pull Sigma.fst hu
    have pcf := hclFW.pull Sigma.fst hu; have paf := hasFW.pull Sigma.fst hu
    have pclRow := readTable_writer pw pcf (fun z : Rows rrU => z.2) idx
    let clOf (z : Rows rrU) : Transcript (wkFn z) := fun j =>
      cfVal z.1 (finProdFinEquiv (z.2, ⟨j.val, j.isLt.trans_le (M.widthLe (nu z.1) z.2.val z.2.isLt)⟩))
    have pcl : Writes us (fun z => List.ofFn (clOf z)) :=
      (pclRow.take pwk).eq fun z => List.ext_getElem
        (by simp [wkFn, wP, M.widthLe (nu z.1) z.2.val z.2.isLt]) fun j hj _ => by
          simp [wkFn, clOf, AdaptiveSATBlocks.readTable]
    have pcnt : Counts us (fun z => countBits (clOf z)) :=
      Counts.bits pwk clOf (Tests.digit (pcl.row wkFn) (fun y => y.2) (Counts.column us wkFn))
    have pcExp := hcCnt.pull (fun z : Rows rrU => z) (idx.unary.append hu)
    have pcntOk := Counts.equal pcnt pcExp
    let satBit (z : Rows rrU) (j : Fin (wkFn z)) : Bool :=
      !clOf z j || (paddedCircuit (qP.eval (nu z.1)) (M.batchQuery (nu z.1) (uVal z.1) (rVal z.1) (mVal z.1) z.2
        (runCheck (nu z.1) (uVal z.1) (rVal z.1) (mVal z.1) (cVal z.1) (cfVal z.1) (afVal z.1) z.2.val).1 j)).eval
        (AdaptiveSATBlocks.readTable (afVal z.1) (finProdFinEquiv (z.2, ⟨j.val, j.isLt.trans_le (M.widthLe (nu z.1) z.2.val z.2.isLt)⟩)))
    have psatOk : Tests us (fun z => (List.finRange (wkFn z)).all (satBit z)) := by
      refine (Tests.allBits pwk satBit ?_).same fun z => ?_
      · have hbit := Tests.digit (pcl.row wkFn) (fun y => y.2) (Counts.column us wkFn)
        have hqry := M.batchQueryClocked.pull (fun y : Rows wkFn => ⟨nu y.1.1, uVal y.1.1, rVal y.1.1, mVal y.1.1,
            ⟨y.1.2, ⟨(runCheck (nu y.1.1) (uVal y.1.1) (rVal y.1.1) (mVal y.1.1) (cVal y.1.1) (cfVal y.1.1) (afVal y.1.1) y.1.2.val).1,
              hst_len y.1.1 y.1.2.val⟩, y.2⟩⟩)
          ((Counts.row pn wkFn).unary.pair ((pu.row wkFn).pair ((pr.row wkFn).pair ((pm.row wkFn).pair
            ((Counts.row idx wkFn).unary.pair ((hstW.row wkFn).pair (Counts.column us wkFn).unary))))))
        have hflatIdx := Counts.add (Counts.mul (Counts.row idx wkFn) (Counts.row pw wkFn)) (Counts.column us wkFn)
        let asgnOf (y : Rows wkFn) : Transcript (qP.eval (nu y.1.1)) :=
          AdaptiveSATBlocks.readTable (afVal y.1.1) (finProdFinEquiv (y.1.2, ⟨y.2.val, y.2.isLt.trans_le (M.widthLe (nu y.1.1) y.1.2.val y.1.2.isLt)⟩))
        have hasgn : Writes (rowInput us wkFn) (fun y => List.ofFn (asgnOf y)) := readTable_writer (Counts.row pq wkFn) (paf.row wkFn)
          (fun y : Rows wkFn => finProdFinEquiv (y.1.2, ⟨y.2.val, y.2.isLt.trans_le (M.widthLe (nu y.1.1) y.1.2.val y.1.2.isLt)⟩))
          (hflatIdx.same fun y => by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
        exact hbit.not.or (SATPorts.padded_writer hqry asgnOf hasgn fun y => M.queryLen (nu y.1.1) _ _ _ _ _ _)
      · apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_ofFn, List.mem_finRange, true_implies, id_eq]
        exact ⟨fun h i => h _ ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ => hi ▸ h i⟩
    have pnextSt := M.stepClocked.pull (fun z : Rows rrU => ⟨nu z.1, uVal z.1, rVal z.1, mVal z.1,
        ⟨z.2, ⟨(runCheck (nu z.1) (uVal z.1) (rVal z.1) (mVal z.1) (cVal z.1) (cfVal z.1) (afVal z.1) z.2.val).1,
          hst_len z.1 z.2.val⟩, clOf z⟩⟩)
      (pn.unary.pair (pu.pair (pr.pair (pm.pair (idx.unary.pair (hstW.pair pcl))))))
    refine (pnextSt.pair ((hokT.and pcntOk).and psatOk)).eq fun z => by
      dsimp only [stEnc, runCheck, l2RunCheck]; split_ifs with h
      · rfl
      · exact (h z.2.isLt).elim
  obtain ⟨hfinSt, hfinOk⟩ := read_frame (s := fun u : U => src u.1)
    (w := fun u : U => (runCheck (nu u) (uVal u) (rVal u) (mVal u) (cVal u) (cfVal u) (afVal u) (rrU u)).1)
    (r := fun u : U => [(runCheck (nu u) (uVal u) (rVal u) (mVal u) (cVal u) (cfVal u) (afVal u) (rrU u)).2]) hiter
  have hfinOkT : Tests (fun u : U => src u.1) (fun u : U =>
      (runCheck (nu u) (uVal u) (rVal u) (mVal u) (cVal u) (cfVal u) (afVal u) (rrU u)).2) := hfinOk
  have houtT : Tests (fun u : U => src u.1) (fun u : U => if wantBit then
      (encField (M.finish (nu u) (uVal u) (rVal u) (mVal u)
        (runCheck (nu u) (uVal u) (rVal u) (mVal u) (cVal u) (cfVal u) (afVal u) (rrU u)).1))[CountAccess.index ((ru u).drop (totLen (nu u)))]?.getD false
      else true) := by
    cases wantBit
    · exact Writes.fixed _ [true]
    · have hfinOut := M.finishClocked.pull (fun u : U => ⟨nu u, uVal u, rVal u, mVal u,
          ⟨(runCheck (nu u) (uVal u) (rVal u) (mVal u) (cVal u) (cfVal u) (afVal u) (rrU u)).1, hst_len u (rrU u)⟩⟩)
        (rhn.unary.pair (huW.pair (hrW.pair (hmW.pair hfinSt))))
      exact hfinOut.bit (CountAccess.read (rhrest.drop rhtot)).1
  exact ((hcanonW.and hfinOkT).and houtT).same fun u => by
    dsimp only [test, nu, ru, rrU, uVal, rVal, mVal, cVal, cfVal, afVal]
    exact (ite_eq_left u.2).symm

theorem cert_exists_in_np {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) : InNP (CertExistsLang M) :=
  cert_lang_in_np M false

theorem cert_bit_in_np {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) : InNP (CertBitLang M) :=
  cert_lang_in_np M true

/-- **L2 Single-Batch List Extraction (`§A.2.2`)**: Given an adaptive batched SAT-oracle
protocol `M` and a (possibly advised) trajectory predictor `P`, extract a single
non-adaptive SAT-batch `WeakListAlgorithm` of the exact same list size `P.listSize`
and advice length `P.advLen` (so uniform predictors yield uniform algorithms!). -/
noncomputable def l2_extract_weak_list {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    {poly : ∀ n, MvPolynomial (Fin (dim.eval n)) (Residue (modulus n))}
    (M : BatchedSATProtocol dim fieldBits modulus) (P : TrajectoryPredictor M)
    (cut : Nat) (rhoInv : Polynomial Nat)
    (hrhoPos : ∀ n, cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, cut ≤ n →
      Fintype.card ((Fin (dim.eval n) → Coefficients (fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount poly M P n) :
    {A : WeakListAlgorithm dim fieldBits modulus cut poly //
      A.listSize = P.listSize ∧ A.advLen = P.advLen ∧ A.rhoInv = rhoInv} := by
  let gE := Classical.choose (sat_reduction (cert_exists_in_np M))
  have hgE : ∀ w, CircuitSATGeneratorTM.SAT (gE.generate w) ↔ CertExistsLang M w :=
    Classical.choose_spec (sat_reduction (cert_exists_in_np M))
  let gB := Classical.choose (sat_reduction (cert_bit_in_np M))
  have hgB : ∀ w, CircuitSATGeneratorTM.SAT (gB.generate w) ↔ CertBitLang M w :=
    Classical.choose_spec (sat_reduction (cert_bit_in_np M))
  let wordLenE : Polynomial Nat := X + 1 + dim * fieldBits + M.coins + fieldBits + M.rounds * M.widthBound
  let wordLenB : Polynomial Nat := wordLenE + fieldBits + 1
  let capE := (BitMachineCompose.sizeBound (timedGenerator gE)).comp wordLenE
  let capB := (BitMachineCompose.sizeBound (timedGenerator gB)).comp wordLenB
  let qCap := capE + capB
  let slotsP := P.listSize * (C 1 + fieldBits)
  have hsl_eq (n : Nat) : slotsP.eval n = P.listSize.eval n * (1 + fieldBits.eval n) := by
    simp only [slotsP, eval_mul, eval_add, eval_C]
  have h1pos (n : Nat) : 0 < 1 + fieldBits.eval n := Nat.add_pos_left Nat.one_pos _
  let askFn (n : Nat) (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
      (r : Transcript (M.coins.eval n)) (a : Transcript (P.advLen.eval n))
      (m : Coefficients (fieldBits.eval n)) (slot : Fin (slotsP.eval n)) : List Bool :=
    let bk := finProdFinEquiv.symm (finCast (hsl_eq n) slot)
    let c := P.predict n u r a m bk.1
    if hk : bk.2.val = 0 then gE.generate (certExistsWord M u r m c)
    else gB.generate (certBitWord M u r m c ⟨bk.2.val - 1, by have := bk.2.isLt; omega⟩)
  let listOutFn (n : Nat) (_u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
      (_r : Transcript (M.coins.eval n)) (_a : Transcript (P.advLen.eval n))
      (_m : Coefficients (fieldBits.eval n)) (ans : Transcript (slotsP.eval n))
      (b : Fin (P.listSize.eval n)) : Option (Coefficients (fieldBits.eval n)) :=
    let ans' := trCast (hsl_eq n) ans
    if ans' (finProdFinEquiv (b, ⟨0, h1pos n⟩)) then
      some (transcriptToCoeff (fieldBits.eval n) fun j : Fin (fieldBits.eval n) =>
        ans' (finProdFinEquiv (b, ⟨j.val + 1, by have := j.isLt; omega⟩)))
    else none
  have hlenE (n u r m c) : (gE.generate (certExistsWord M (n := n) u r m c)).length ≤ capE.eval n := by
    have h1 := BitMachineCompose.output_length (timedGenerator gE) (certExistsWord M (n := n) u r m c)
    have h2 : (certExistsWord M (n := n) u r m c).length ≤ wordLenE.eval n := by
      simp [certExistsWord, wordLenE, unary_length, encFieldVec_length, encField_length, encCountVec_length]; omega
    exact h1.trans (by rw [show capE.eval n = _ from eval_comp]; exact nat_polynomial_eval_monotone _ h2)
  have hlenB (n u r m c j) : (gB.generate (certBitWord M (n := n) u r m c j)).length ≤ capB.eval n := by
    have h1 := BitMachineCompose.output_length (timedGenerator gB) (certBitWord M (n := n) u r m c j)
    have h2 : (certBitWord M (n := n) u r m c j).length ≤ wordLenB.eval n := by
      have := j.isLt
      simp [certBitWord, certExistsWord, wordLenB, wordLenE, unary_length, encFieldVec_length, encField_length, encCountVec_length]; omega
    exact h1.trans (by rw [show capB.eval n = _ from eval_comp]; exact nat_polynomial_eval_monotone _ h2)
  refine ⟨⟨P.listSize, rhoInv, M.coins, slotsP, qCap, P.advLen, P.adv, askFn, ?_, listOutFn, ?_, ?_, hrhoPos, ?_⟩, rfl, rfl, rfl⟩
  · intro n u r a m slot; dsimp only [askFn]; split_ifs
    · exact (hlenE _ _ _ _ _).trans (by simp [qCap])
    · exact (hlenB _ _ _ _ _ _).trans (by simp [qCap])
  · -- `askClocked`
    let Dom := Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
      Transcript (M.coins.eval n) × Transcript (P.advLen.eval n) × Coefficients (fieldBits.eval n) × Fin (slotsP.eval n)
    let src (z : Dom) := frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
      (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (unary z.2.2.2.2.2.val)))))
    obtain ⟨hun, r1⟩ := read_frame (s := src) (w := fun z => unary z.1) (r := fun z => frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (unary z.2.2.2.2.2.val))))) (Writes.input src)
    obtain ⟨hu, r2⟩ := read_frame (s := src) (w := fun z => encFieldVec z.2.1) (r := fun z => frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (unary z.2.2.2.2.2.val)))) r1
    obtain ⟨hr, r3⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.1) (r := fun z => frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (unary z.2.2.2.2.2.val))) r2
    obtain ⟨ha, r4⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.2.1) (r := fun z => frame (encField z.2.2.2.2.1) (unary z.2.2.2.2.2.val)) r3
    obtain ⟨hm, hsl⟩ := read_frame (s := src) (w := fun z => encField z.2.2.2.2.1) (r := fun z => unary z.2.2.2.2.2.val) r4
    have hn := read_unary hun
    have hslot := read_unary hsl
    have hh1 := Counts.add (Counts.constant src 1) (Counts.eval hn fieldBits)
    let bk (z : Dom) := finProdFinEquiv.symm (finCast (hsl_eq z.1) z.2.2.2.2.2)
    have hb : Counts src (fun z => (bk z).1.val) := (Counts.div hslot hh1).same fun z => by simp [bk, finProdFinEquiv]
    have hk : Counts src (fun z => (bk z).2.val) := (Counts.mod hslot hh1).same fun z => by simp [bk, finProdFinEquiv]
    let rr (z : Dom) := M.rounds.eval z.1
    have hcCnt : Counts (rowInput src rr) (fun y => (P.predict y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2.1 (bk y.1).1 y.2).val) :=
      P.predictClocked.pull (fun y : Rows rr =>
          ⟨y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2.1, y.1.2.2.2.2.1, (bk y.1).1, y.2⟩)
        ((hun.row rr).pair ((hu.row rr).pair ((hr.row rr).pair ((ha.row rr).pair ((hm.row rr).pair
          ((Counts.row hb rr).unary.pair (Counts.column src rr).unary))))))
    have hcW := encCountVec_writer (Counts.eval hn M.widthBound) (Counts.eval hn M.rounds)
      (c := fun z => P.predict z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 (bk z).1) hcCnt
    have hwordE : Writes src (fun z => certExistsWord M z.2.1 z.2.2.1 z.2.2.2.2.1
        (P.predict z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 (bk z).1)) :=
      (((hun.append hu).append hr).append hm).append hcW
    have hE := hwordE.map (g := gE.generate) ⟨gE, rfl⟩
    have hwordB := hwordE.append (Counts.sub hk (Counts.constant src 1)).unary
    have hB := hwordB.map (g := gB.generate) ⟨gB, rfl⟩
    exact (Writes.branch (Counts.equal hk (Counts.constant src 0)) hE hB).eq fun z => by
      dsimp only [askFn, bk]
      by_cases h0 : (finProdFinEquiv.symm (finCast (hsl_eq z.1) z.2.2.2.2.2)).2.val = 0
      · simp only [h0, decide_true, ↓reduceIte, ↓reduceDIte]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]; rfl
  · -- `listOutClocked`
    let Dom := Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
      Transcript (M.coins.eval n) × Transcript (P.advLen.eval n) × Coefficients (fieldBits.eval n) × Transcript (slotsP.eval n)
    let src (z : Dom) := frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
      (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (List.ofFn z.2.2.2.2.2)))))
    obtain ⟨hun, r1⟩ := read_frame (s := src) (w := fun z => unary z.1) (r := fun z => frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (List.ofFn z.2.2.2.2.2))))) (Writes.input src)
    obtain ⟨_, r2⟩ := read_frame (s := src) (w := fun z => encFieldVec z.2.1) (r := fun z => frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (List.ofFn z.2.2.2.2.2)))) r1
    obtain ⟨_, r3⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.1) (r := fun z => frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (List.ofFn z.2.2.2.2.2))) r2
    obtain ⟨_, r4⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.2.1) (r := fun z => frame (encField z.2.2.2.2.1) (List.ofFn z.2.2.2.2.2)) r3
    obtain ⟨_, hans⟩ := read_frame (s := src) (w := fun z => encField z.2.2.2.2.1) (r := fun z => List.ofFn z.2.2.2.2.2) r4
    have hn := read_unary hun
    have hB := Counts.eval hn P.listSize
    have hh := Counts.eval hn fieldBits
    have hh1 := Counts.add (Counts.constant src 1) hh
    let rb (z : Dom) := P.listSize.eval z.1
    refine Writes.encVec_w hB _ ?_
    have hans' : Writes src (fun z => List.ofFn (trCast (hsl_eq z.1) z.2.2.2.2.2)) :=
      hans.eq fun z => (list_ofFn_trCast (hsl_eq z.1) z.2.2.2.2.2).symm
    have hrow := readTable_writer (Counts.row hh1 rb) (hans'.row rb) (fun y => y.2) (Counts.column src rb)
    have hflag := hrow.head
    have hbody := hrow.drop (Counts.constant _ 1)
    refine (Writes.branch hflag (Writes.encOpt_some (w := fun y => fieldBits.eval y.1.1) hbody)
      (Writes.encOpt_none (Counts.row hh rb))).eq fun y => ?_
    let row := AdaptiveSATBlocks.readTable (m := P.listSize.eval y.1.1) (n := 1 + fieldBits.eval y.1.1)
      (trCast (hsl_eq y.1.1) y.1.2.2.2.2.2) y.2
    have hhd : (List.ofFn row).headD false = row ⟨0, h1pos y.1.1⟩ := by
      cases h : List.ofFn row with
      | nil => exact absurd (congrArg List.length h) (by simp)
      | cons b bs =>
        have h0 := congrArg (fun l => l[0]?) h
        simp [h1pos y.1.1] at h0
        exact h0.symm
    have hdr : (List.ofFn row).drop 1 = List.ofFn fun j : Fin (fieldBits.eval y.1.1) => row ⟨j.val + 1, by have := j.isLt; omega⟩ := by
      refine List.ext_getElem (by simp) fun j _ _ => by simp
    change (if (List.ofFn row).headD false = true then _ else _) = _
    rw [hhd, hdr]
    dsimp only [listOutFn, row, AdaptiveSATBlocks.readTable]
    by_cases h0 : trCast (hsl_eq y.1.1) y.1.2.2.2.2.2 (finProdFinEquiv (y.2, ⟨0, h1pos y.1.1⟩)) = true
    · simp only [h0, ↓reduceIte, Option.map_some, encField_transcriptToCoeff]
    · simp only [h0, ↓reduceIte, Bool.false_eq_true, Option.map_none]
  · -- `hit`
    intro n hge
    refine (hhit n hge).trans (Nat.mul_le_mul_left _ (eventCount_mono ?_))
    rintro ⟨u, r⟩ ⟨hout_eq, b, hb_cnt⟩
    refine ⟨b, ?_⟩
    have hcert_can : M.IsCertified answerBit u r (modulus n) (M.canonicalAnswers answerBit u r (modulus n)) := by
      intro i j hj
      have hst : ∀ k ≤ M.rounds.eval n, M.replayStateAux u r (modulus n) (M.canonicalAnswers answerBit u r (modulus n)) k =
          M.canonicalStateAux answerBit u r (modulus n) k := fun k => by
        induction k with
        | zero => intro _; rfl
        | succ k ih => intro hk; dsimp only [BatchedSATProtocol.replayStateAux, BatchedSATProtocol.canonicalStateAux]; rw [dite_eq_left (Nat.lt_of_succ_le hk), dite_eq_left (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk)]; rfl
      dsimp only [BatchedSATProtocol.replayQuery]; rw [hst i.val (le_of_lt i.isLt)]; exact hj
    have hE_true : answerBit (askFn n u r (P.adv n) (modulus n)
        (finCast (hsl_eq n).symm (finProdFinEquiv (b, (⟨0, h1pos n⟩ : Fin (1 + fieldBits.eval n)))))) = true := by
      dsimp only [askFn, finCast]; simp only [Fin.eta, Equiv.symm_apply_apply, ↓reduceDIte, answerBit_eq_true_iff, hgE]
      exact ⟨n, u, r, modulus n, P.predict n u r (P.adv n) (modulus n) b,
        M.canonicalAnswers answerBit u r (modulus n), rfl, hcert_can, fun i => (hb_cnt i).symm⟩
    have hB_eq (j : Fin (fieldBits.eval n)) : answerBit (askFn n u r (P.adv n) (modulus n)
        (finCast (hsl_eq n).symm (finProdFinEquiv (b, (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (1 + fieldBits.eval n)))))) =
        vectorCode (fieldBits.eval n) (M.canonicalOutput answerBit u r (modulus n)) j := by
      apply Bool.eq_iff_iff.mpr
      dsimp only [askFn, finCast]; simp only [Fin.eta, Equiv.symm_apply_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel, answerBit_eq_true_iff, hgB]
      constructor
      · rintro ⟨n', u', r', m', c', j', claim', hw, hcert', hcnt', hbit'⟩
        have hn' : n = n' := by
          have hi := congrArg CountAccess.index hw
          simp only [certBitWord, certExistsWord, List.append_assoc, CountAccess.index_eq] at hi; exact hi
        subst hn'
        have hdrop := congrArg (fun l => l.drop (n + 1)) hw
        simp only [certBitWord, certExistsWord, List.append_assoc, List.drop_left' (unary_length n)] at hdrop
        have hl1 : ∀ x : Fin (dim.eval n) → Coefficients (fieldBits.eval n), (encFieldVec x).length = dim.eval n * fieldBits.eval n := encFieldVec_length
        obtain ⟨hu', hdrop⟩ := (List.append_inj hdrop ((hl1 _).trans (hl1 _).symm))
        obtain ⟨hr', hdrop⟩ := (List.append_inj hdrop (by simp))
        obtain ⟨hm', hdrop⟩ := (List.append_inj hdrop ((encField_length _).trans (encField_length _).symm))
        obtain ⟨hc', hj'⟩ := (List.append_inj hdrop ((encCountVec_length _).trans (encCountVec_length _).symm))
        have hu_eq : u = u' := by
          funext i; apply (vectorCode _).injective; funext k
          have hs : ∀ v : Fin (dim.eval n) → Coefficients (fieldBits.eval n),
              (encFieldVec v)[i.val * fieldBits.eval n + k.val]? = some (vectorCode _ (v i) k) := fun v => by
            have := congrArg (fun l => l[k.val]?) (encVec_get_slice (fieldBits.eval n) (fun t => encField (v t)) (fun _ => encField_length _) i)
            rw [List.getElem?_take_of_lt k.isLt, List.getElem?_drop] at this
            simpa [encFieldVec, encField, Uniform.coeffs] using this
          have := congrArg (fun l => l[i.val * fieldBits.eval n + k.val]?) hu'
          rw [hs, hs] at this; exact Option.some.inj this
        have hr_eq : r = r' := funext fun i => by simpa using congrArg (fun l => l[i.val]?) hr'
        have hm_eq : modulus n = m' := by
          apply (vectorCode _).injective; funext k
          simpa [encField, Uniform.coeffs] using congrArg (fun l => l[k.val]?) hm'
        have hc_eq : P.predict n u r (P.adv n) (modulus n) b = c' := by
          funext i; apply Fin.ext
          have := congrArg (fun l => countBits fun k : Fin (M.widthBound.eval n) => (l[k.val]?).getD false)
            (congrArg (fun l => (l.drop (i.val * M.widthBound.eval n)).take (M.widthBound.eval n)) hc')
          rw [encCountVec_get_eq, encCountVec_get_eq] at this
          simpa [countBits_lt_eq (Nat.le_of_lt_succ (Fin.isLt _))] using this
        have hj_eq : j = j' := Fin.ext (by
          have := congrArg CountAccess.index hj'
          rw [← List.append_nil (unary j.val), ← List.append_nil (unary j'.val),
            CountAccess.index_eq, CountAccess.index_eq] at this
          exact this)
        subst hu_eq hr_eq hm_eq hc_eq hj_eq
        have heq_cnt : M.claimCounts claim' = M.canonicalCounts answerBit u r (modulus n) :=
          funext fun i => (hcnt' i).trans (hb_cnt i)
        rw [← ((l2_trajectory_uniqueness M answerBit u r (modulus n) claim' hcert').2 heq_cnt).2]
        exact hbit'
      · intro hb_true
        refine ⟨n, u, r, modulus n, P.predict n u r (P.adv n) (modulus n) b, j,
          M.canonicalAnswers answerBit u r (modulus n), rfl, hcert_can, fun i => (hb_cnt i).symm, ?_⟩
        rw [((l2_trajectory_uniqueness M answerBit u r (modulus n) _ hcert_can).2 rfl).2]; exact hb_true
    dsimp only [listOutFn]
    have hE' : trCast (hsl_eq n) (fun slot => answerBit (askFn n u r (P.adv n) (modulus n) slot))
        (finProdFinEquiv (b, (⟨0, h1pos n⟩ : Fin (1 + fieldBits.eval n)))) = true := hE_true
    rw [ite_eq_left hE', Option.map_some, Option.some.injEq, ← hout_eq]
    congr 1; dsimp only [transcriptToCoeff]
    exact (congrArg (vectorCode _).symm (funext fun j => hB_eq j)).trans ((vectorCode _).symm_apply_apply _)

/-! ### Part 3: L2 collapse, non-predictability, min-entropy, and small-product corollaries -/

theorem l2_two_sided_advice {L : List Bool → Prop} (base : WeakListBase L)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (hfield : ∀ n, base.cut ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) (rhoInv.eval n)) :
    TwoSidedAdvice L := by
  obtain ⟨A, hB, _, hρ⟩ := l2_extract_weak_list (poly := base.poly) M P base.cut rhoInv hrhoPos hhit
  exact l1_two_sided_advice ⟨base, A, fun n hge => by rw [hB, hρ]; exact hfield n hge⟩

theorem l2_collapse_ph {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (hfield : ∀ n, base.cut ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) (rhoInv.eval n)) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := by
  obtain ⟨A, hB, _, hρ⟩ := l2_extract_weak_list (poly := base.poly) M P base.cut rhoInv hrhoPos hhit
  exact l1_collapse_ph hak ⟨base, A, fun n hge => by rw [hB, hρ]; exact hfield n hge⟩ hchk hcov

theorem l2_collapse_zpp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (hbpp : ∀ K, InPH K → InBPPNP K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (hfield : ∀ n, base.cut ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) (rhoInv.eval n)) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = InZPPNP ∧ InZPPNP = InBPPNP := by
  obtain ⟨A, hB, _, hρ⟩ := l2_extract_weak_list (poly := base.poly) M P base.cut rhoInv hrhoPos hhit
  exact l1_collapse_zpp hak ⟨base, A, fun n hge => by rw [hB, hρ]; exact hfield n hge⟩ hchk hcov hbpp

theorem l2_collapse_pp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (hsharp : ∀ K, InPSharpP K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (hfield : ∀ n, base.cut ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) (rhoInv.eval n)) :
    InPSharpP = InPH ∧ InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := by
  obtain ⟨A, hB, _, hρ⟩ := l2_extract_weak_list (poly := base.poly) M P base.cut rhoInv hrhoPos hhit
  exact l1_collapse_pp hak ⟨base, A, fun n hge => by rw [hB, hρ]; exact hfield n hge⟩ hchk hcov hsharp

/-- **L2 Infinitely-Many-Lengths Unpredictability**: Unless `PH = Σ₂^p`, for every
batched SAT protocol `M`, every polynomial-size (possibly advised) predictor `P`,
and every constant `c`, there are infinitely many `n` with joint hit probability
`< (n + 1)^{-c}`. -/
theorem l2_frequent_unpredictable {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (hno : InPH ≠ InSigmaTwo) (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (c : Nat)
    (hfield : ∃ cutF, ∀ n, cutF ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) ((n + 1) ^ c)) :
    ∀ cut0 : Nat, ∃ n : Nat, cut0 ≤ n ∧
      (n + 1) ^ c * jointPredictCount base.poly M P n <
        Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) := by
  obtain ⟨cutF, hfieldF⟩ := hfield
  intro cut0
  by_contra h
  push Not at h
  let cut' := max base.cut (max cutF cut0)
  let base' : WeakListBase L := { base with
    cut := cut'
    posBits := fun n hn => base.posBits n (le_trans (le_max_left _ _) hn)
    irred := fun n hn => base.irred n (le_trans (le_max_left _ _) hn)
    embCorrect := fun n hn => base.embCorrect n (le_trans (le_max_left _ _) hn) }
  let rhoP : Polynomial Nat := (X + 1) ^ c
  have ⟨e1, _⟩ := l2_collapse_ph hak base' hchk hcov M P rhoP
    (fun n _ => by simp only [rhoP, eval_pow, eval_add, eval_X, eval_one]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
    (fun n hn => by simpa [rhoP] using h n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
    (fun n hn => by simpa [rhoP] using hfieldF n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  exact hno e1

/-- **L2 Superlogarithmic Min-Entropy Corollary (`§A.2.3`)**: Unless `PH = Σ₂^p`,
for every constant `c`, infinitely many `n` satisfy
`max_v Pr[M = Z ∧ C = v] < (n + 1)^{-c}` (and if `Pr[M = Z] ≥ (n + 1)^{-a}`, then
`max_v Pr[C = v | M = Z] < (n + 1)^{-(c - a)}`). -/
theorem l2_min_entropy_superlog {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (hno : InPH ≠ InSigmaTwo) (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (c : Nat)
    (hfield : ∃ cutF, ∀ n, cutF ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) 1 ((n + 1) ^ c)) :
    ∀ cut0 : Nat, ∃ n : Nat, cut0 ≤ n ∧
      ∀ v : Fin (M.rounds.eval n) → Nat,
        (n + 1) ^ c * eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
          (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
            MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n) ∧
            M.canonicalCounts answerBit p.1 p.2 (base.modulus n) = v) <
          Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) := by
  let V (n : Nat) := Fin (M.rounds.eval n) → Fin (M.widthBound.eval n + 1)
  let score (n : Nat) (v : V n) : Nat :=
    eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
      (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
        MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n) ∧
        ∀ i, (v i).val = M.canonicalCounts answerBit p.1 p.2 (base.modulus n) i)
  have hmax (n : Nat) : ∃ v : V n, ∀ w : V n, score n w ≤ score n v := by
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (score n) ⟨fun _ => ⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
    exact ⟨v, fun w => hv w (Finset.mem_univ w)⟩
  choose vStar hvStar using hmax
  let advFn (n : Nat) : Transcript ((M.rounds * M.widthBound).eval n) := by
    have he := encCountVec_length (vStar n)
    refine fun i => (encCountVec (M.widthBound.eval n) (vStar n))[i.val]?.getD false
  have ha_eq (n : Nat) : (M.rounds * M.widthBound).eval n = M.rounds.eval n * M.widthBound.eval n := by
    simp only [eval_mul]
  let P : TrajectoryPredictor M :=
    { listSize := C 1
      advLen := M.rounds * M.widthBound
      adv := advFn
      predict := fun n _ _ a _ _ => decCountVec (M.rounds.eval n) (M.widthBound.eval n) (trCast (ha_eq n) a)
      predictClocked := by
        let Dom := Σ n : Nat, (Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) ×
          Transcript (M.coins.eval n) × Transcript ((M.rounds * M.widthBound).eval n) ×
          Coefficients (base.fieldBits.eval n) × Fin ((C 1 : Polynomial Nat).eval n) × Fin (M.rounds.eval n)
        let src (z : Dom) := frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1)
            (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val))))))
        obtain ⟨hun, r1⟩ := read_frame (s := src) (w := fun z => unary z.1) (r := fun z => frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val)))))) (Writes.input src)
        obtain ⟨_, r2⟩ := read_frame (s := src) (w := fun z => encFieldVec z.2.1) (r := fun z => frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val))))) r1
        obtain ⟨_, r3⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.1) (r := fun z => frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val)))) r2
        obtain ⟨ha, r4⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.2.1) (r := fun z => frame (encField z.2.2.2.2.1) (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val))) r3
        obtain ⟨_, r5⟩ := read_frame (s := src) (w := fun z => encField z.2.2.2.2.1) (r := fun z => frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val)) r4
        obtain ⟨_, hi⟩ := read_frame (s := src) (w := fun z => unary z.2.2.2.2.2.1.val) (r := fun z => unary z.2.2.2.2.2.2.val) r5
        have hn := read_unary hun
        have hw := Counts.eval hn M.widthBound
        let rwb (z : Dom) := M.widthBound.eval z.1
        have ha' : Writes src (fun z => List.ofFn (trCast (ha_eq z.1) z.2.2.2.1)) :=
          ha.eq fun z => (list_ofFn_trCast (ha_eq z.1) z.2.2.2.1).symm
        have hrow := readTable_writer hw ha' (fun z => z.2.2.2.2.2.2) (read_unary hi)
        exact Counts.bits hw _ (Tests.digit (hrow.row rwb) (fun y => y.2) (Counts.column src rwb)) }
  have hpred_eq (n : Nat) : decCountVec (M.rounds.eval n) (M.widthBound.eval n) (trCast (ha_eq n) (advFn n)) = vStar n := by
    funext i; apply Fin.ext; dsimp only [decCountVec]
    have hrt : AdaptiveSATBlocks.readTable (m := M.rounds.eval n) (n := M.widthBound.eval n)
        (trCast (ha_eq n) (advFn n)) i = fun j => decide (j.val < (vStar n i).val) := by
      funext j
      have := congrArg (fun l => (l[j.val]?).getD false) (encCountVec_get_eq (vStar n) i)
      rw [List.getElem?_take_of_lt j.isLt, List.getElem?_drop] at this
      simpa [advFn, AdaptiveSATBlocks.readTable, trCast_apply, finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using this
    rw [hrt, countBits_lt_eq (Nat.le_of_lt_succ (vStar n i).isLt)]
  intro cut0
  obtain ⟨n, hn, hlt⟩ := l2_frequent_unpredictable hak hno base hchk hcov M P c
    (by simpa [P] using hfield) cut0
  refine ⟨n, hn, fun v => ?_⟩
  by_cases hbd : ∀ i : Fin (M.rounds.eval n), v i ≤ M.widthBound.eval n
  · let vf : V n := fun i => ⟨v i, Nat.lt_succ_of_le (hbd i)⟩
    have hle1 : eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
        (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
          MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n) ∧
          M.canonicalCounts answerBit p.1 p.2 (base.modulus n) = v) ≤ score n vf :=
      eventCount_mono fun p ⟨ho, hc⟩ => ⟨ho, fun i => (congrFun hc i).symm⟩
    have hle2 : score n vf ≤ score n (vStar n) := hvStar n vf
    have hle3 : score n (vStar n) ≤ jointPredictCount base.poly M P n :=
      eventCount_mono fun p ⟨ho, hc⟩ => ⟨ho, ⟨0, by simp [P]⟩, fun i => by
        dsimp only [P]; rw [hpred_eq n]; exact hc i⟩
    exact (Nat.mul_le_mul_left _ (hle1.trans (hle2.trans hle3))).trans_lt hlt
  · have hzero : eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
        (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
          MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n) ∧
          M.canonicalCounts answerBit p.1 p.2 (base.modulus n) = v) = 0 := by
      refine Nat.eq_zero_of_le_zero ((eventCount_mono (Q := fun _ => False) ?_).trans (by unfold eventCount; simp))
      rintro p ⟨_, hc⟩
      apply hbd; intro i; rw [← congrFun hc i]
      dsimp only [BatchedSATProtocol.canonicalCounts]
      rw [countBits_eq_card_filter]
      exact (Finset.card_le_univ _).trans (by simp [M.widthLe n i.val i.isLt])
    rw [hzero, Nat.mul_zero]
    exact Fintype.card_pos

/-- Conditional min-entropy form of `l2_min_entropy_superlog`. -/
theorem l2_cond_min_entropy_superlog {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (hno : InPH ≠ InSigmaTwo) (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (a c cutA : Nat)
    (hsucc : ∀ n, cutA ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        (n + 1) ^ a * eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
          (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
            MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n)))
    (hfield : ∃ cutF, ∀ n, cutF ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) 1 ((n + 1) ^ (a + c))) :
    ∀ cut0 : Nat, ∃ n : Nat, cut0 ≤ n ∧
      ∀ v : Fin (M.rounds.eval n) → Nat,
        (n + 1) ^ c * eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
          (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
            MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n) ∧
            M.canonicalCounts answerBit p.1 p.2 (base.modulus n) = v) <
          eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
            (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
              MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n)) := by
  intro cut0
  obtain ⟨n, hn, hlt⟩ := l2_min_entropy_superlog hak hno base hchk hcov M (a + c) hfield (max cut0 cutA)
  refine ⟨n, le_trans (le_max_left _ _) hn, fun v => ?_⟩
  have h1 := (hlt v).trans_le (hsucc n (le_trans (le_max_right _ _) hn))
  rw [pow_add, Nat.mul_assoc] at h1
  exact Nat.lt_of_mul_lt_mul_left h1

private theorem mixedRadix_surj (w : Nat → Nat) :
    ∀ (R : Nat) (c : Fin R → Nat), (∀ i, c i < w i + 1) →
      ∃ idx < mixedRadixSuffixProd w R 0, ∀ i : Fin R, mixedRadixDigit w R i.val idx = c i := by
  intro R; induction R with
  | zero => intro _ _; exact ⟨0, by simp [mixedRadixSuffixProd], fun i => i.elim0⟩
  | succ R ih =>
    intro c hc
    obtain ⟨idx', hlt', hdig'⟩ := ih (fun i => c i.castSucc) (fun i => hc i.castSucc)
    let m := w R + 1
    have hm : 0 < m := Nat.succ_pos _
    have hsuf (k : Nat) (hk : k ≤ R) :
        mixedRadixSuffixProd w (R + 1) k = mixedRadixSuffixProd w R k * m := by
      unfold mixedRadixSuffixProd
      have hsub : R + 1 - k = (R - k) + 1 := by omega
      have hgen : ∀ t : Nat, t = (R - k) + 1 →
          (∏ i : Fin t, (w (k + i.val) + 1)) = (∏ i : Fin (R - k), (w (k + i.val) + 1)) * m := by
        rintro _ rfl; rw [Fin.prod_univ_castSucc]; simp [m, show k + (R - k) = R by omega]
      exact hgen _ hsub
    have hsufR : mixedRadixSuffixProd w (R + 1) (R + 1) = 1 := by simp [mixedRadixSuffixProd]
    refine ⟨idx' * m + c (Fin.last R), ?_, fun i => ?_⟩
    · rw [hsuf 0 (Nat.zero_le R)]
      have hlast : c (Fin.last R) < m := hc (Fin.last R)
      calc idx' * m + c (Fin.last R) < idx' * m + m := Nat.add_lt_add_left hlast _
        _ = (idx' + 1) * m := (Nat.succ_mul _ _).symm
        _ ≤ mixedRadixSuffixProd w R 0 * m := Nat.mul_le_mul_right m hlt'
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [mixedRadixDigit, Fin.val_last, hsufR, Nat.div_one, m]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by simpa [Fin.val_last] using hc (Fin.last R))]
      · simp only [mixedRadixDigit, Fin.val_castSucc]
        rw [hsuf (j.val + 1) j.isLt, Nat.mul_comm (mixedRadixSuffixProd w R (j.val + 1)) m,
          ← Nat.div_div_eq_div_mul, Nat.mul_comm idx' m, Nat.mul_add_div hm,
          show c (Fin.last R) / m = 0 from Nat.div_eq_of_lt (by simpa [m, Fin.val_last] using hc (Fin.last R)), Nat.add_zero]
        exact hdig' j

/-- **Small-count-product uniform predictor (`§A.2.3`)**: Whenever
`∏_i (width n i + 1) ≤ prodBound n`, deterministic mixed-radix enumeration yields
an advice-free `TrajectoryPredictor` hitting `C(u, r)` on **every** `(u, r)`! -/
noncomputable def l2_small_product_predictor {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) (prodBound : Polynomial Nat)
    (hprod : ∀ n, countVectorProduct M n ≤ prodBound.eval n) :
    {P : TrajectoryPredictor M // P.listSize = prodBound ∧ P.advLen = 0 ∧
      ∀ (n : Nat) (u r m), ∃ b : Fin (P.listSize.eval n), ∀ i : Fin (M.rounds.eval n),
        (P.predict n u r (P.adv n) m b i).val = M.canonicalCounts answerBit u r m i} := by
  let P : TrajectoryPredictor M :=
    { listSize := prodBound
      advLen := 0
      adv := fun _ _ => false
      predict := fun n _ _ _ _ b i =>
        ⟨mixedRadixDigit (M.width n) (M.rounds.eval n) i.val b.val, by
          have h1 := Nat.mod_lt (b.val / mixedRadixSuffixProd (M.width n) (M.rounds.eval n) (i.val + 1)) (by omega : 0 < M.width n i.val + 1)
          have h2 := M.widthLe n i.val i.isLt; unfold mixedRadixDigit; omega⟩
      predictClocked := by
        let Dom := Σ n : Nat, (Fin (dim.eval n) → Coefficients (fieldBits.eval n)) ×
          Transcript (M.coins.eval n) × Transcript ((0 : Polynomial Nat).eval n) ×
          Coefficients (fieldBits.eval n) × Fin (prodBound.eval n) × Fin (M.rounds.eval n)
        let src (z : Dom) := frame (unary z.1) (frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1)
          (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1)
            (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val))))))
        obtain ⟨hun, r1⟩ := read_frame (s := src) (w := fun z => unary z.1) (r := fun z => frame (encFieldVec z.2.1) (frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val)))))) (Writes.input src)
        obtain ⟨_, r2⟩ := read_frame (s := src) (w := fun z => encFieldVec z.2.1) (r := fun z => frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val))))) r1
        obtain ⟨_, r3⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.1) (r := fun z => frame (List.ofFn z.2.2.2.1) (frame (encField z.2.2.2.2.1) (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val)))) r2
        obtain ⟨_, r4⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.2.1) (r := fun z => frame (encField z.2.2.2.2.1) (frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val))) r3
        obtain ⟨_, r5⟩ := read_frame (s := src) (w := fun z => encField z.2.2.2.2.1) (r := fun z => frame (unary z.2.2.2.2.2.1.val) (unary z.2.2.2.2.2.2.val)) r4
        obtain ⟨hb, hi⟩ := read_frame (s := src) (w := fun z => unary z.2.2.2.2.2.1.val) (r := fun z => unary z.2.2.2.2.2.2.val) r5
        have hn := read_unary hun; have hbv := read_unary hb; have hiv := read_unary hi
        have hR := Counts.eval hn M.rounds
        have hlen := Counts.sub hR (Counts.add hiv (Counts.constant src 1))
        let pprod (z : Dom) (t : Nat) := ∏ j : Fin t, (M.width z.1 (z.2.2.2.2.2.2.val + 1 + j.val) + 1)
        have hpp_le (z : Dom) (t : Nat) (ht : t ≤ M.rounds.eval z.1 - (z.2.2.2.2.2.2.val + 1)) :
            pprod z t ≤ prodBound.eval z.1 := by
          refine (?_ : pprod z t ≤ countVectorProduct M z.1).trans (hprod z.1)
          dsimp only [pprod, countVectorProduct]
          let emb : Fin t ↪ Fin (M.rounds.eval z.1) :=
            ⟨fun j => ⟨z.2.2.2.2.2.2.val + 1 + j.val, by have := j.isLt; omega⟩,
             fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
          have hemb : (∏ j : Fin t, (M.width z.1 (z.2.2.2.2.2.2.val + 1 + j.val) + 1)) =
              ∏ k ∈ Finset.univ.map emb, (M.width z.1 k.val + 1) :=
            (Finset.prod_map Finset.univ emb (fun k : Fin (M.rounds.eval z.1) => M.width z.1 k.val + 1)).symm
          rw [hemb]
          exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun _ _ _ => Nat.succ_pos _
        let rlen (z : Dom) := M.rounds.eval z.1 - (z.2.2.2.2.2.2.val + 1)
        have hsuf : Counts src (fun z => mixedRadixSuffixProd (M.width z.1) (M.rounds.eval z.1) (z.2.2.2.2.2.2.val + 1)) := by
          refine Writes.boundedSteps (n := rlen) hlen (Counts.eval hn prodBound)
            (fun z t => List.replicate (pprod z t) true) (Counts.constant src 1 |>.eq fun _ => by simp [pprod])
            ?_ fun z t ht => by simpa using hpp_le z t ht
          intro us hu idx cur
          have pn := Counts.pull hn Sigma.fst hu; have pi := Counts.pull hiv Sigma.fst hu
          have pacc : Counts us (fun z => pprod z.1 z.2.val) := cur
          have pwi := M.widthClocked.pull (fun z : Rows rlen => (z.1.1, z.1.2.2.2.2.2.2.val + 1 + z.2.val))
            (pn.unary.pair (Counts.add (Counts.add pi (Counts.constant us 1)) idx).unary)
          exact (Counts.mul pacc (Counts.add pwi (Counts.constant us 1))).same fun z => by
            simp [pprod, Fin.prod_univ_castSucc]
        have hwi := M.widthClocked.pull (fun z : Dom => (z.1, z.2.2.2.2.2.2.val)) (hn.unary.pair hiv.unary)
        exact Counts.mod (Counts.div hbv hsuf) (Counts.add hwi (Counts.constant src 1)) }
  refine ⟨P, rfl, rfl, fun n u r m => ?_⟩
  obtain ⟨idx, hlt, hdig⟩ := mixedRadix_surj (M.width n) (M.rounds.eval n)
    (fun i => M.canonicalCounts answerBit u r m i) fun i => by
      dsimp only [BatchedSATProtocol.canonicalCounts]; rw [countBits_eq_card_filter]
      exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have hprod_eq : mixedRadixSuffixProd (M.width n) (M.rounds.eval n) 0 = countVectorProduct M n := by
    simp [mixedRadixSuffixProd, countVectorProduct]
  rw [hprod_eq] at hlt
  exact ⟨⟨idx, hlt.trans_le (hprod n)⟩, fun i => hdig i⟩

end NPOracle.WeakList
