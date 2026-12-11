import Theoretical.Hierarchy.Toda.TodaTwoBlocksModel
import Theoretical.Hierarchy.Toda.TodaAdviceCheck
import Theoretical.Hierarchy.Advice.CertifiedCheckerResources

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue OracleDecision

attribute [local irreducible] RawParityWitnessVerifierTM.selectedParityFieldWidth positions limit slots width
  rounds RawParityWitnessVerifierTM.parityRepeats adviceBits proofBits

private theorem guard_length (cap : Nat) (tree : OracleDecision (List Bool) Bool)
    (f : BoundedWord cap → Bool) : ((guardQueryWords cap tree).trace f).length ≤
      (tree.trace (extendBoundedWordAnswer f)).length := by
  induction tree with
  | result => exact le_rfl
  | ask w next ih =>
    by_cases h : w.length ≤ cap
    · simp only [guardQueryWords,dite_eq_left h,trace,extendBoundedWordAnswer,List.length_cons]
      exact Nat.succ_le_succ (ih _)
    · simp [guardQueryWords,h,trace]

theorem path_bound {n : Nat} (w : ParityAdviceAddress n) (tape : ParityAdviceTape n)
    (f : ParityAdviceAddress n → Bool) :
    ((boundedParityDecision n w tape).trace f).length ≤ wordParityQueryCountBound n := by
  unfold boundedParityDecision
  split
  · split
    · refine (guard_length _ _ f).trans ((check_word_parity_decision_query_bounds w.val
        (extendBoundedWordAnswer f) _).1.trans ?_)
      unfold wordParityQueryCountBound wordParityFieldCap LocalArithmetization.BinarySumCheckField.target
      gcongr
    · exact Nat.zero_le _
  · exact Nat.zero_le _

set_option synthInstance.maxSize 512

variable (A : PolynomialSATBatchDecision) (F : ∀ n, FieldEncoding n) {n : Nat}

private theorem pack_path (xs : List (Bool × ProofTable A n)) (fit : xs.length ≤ wordParityQueryCountBound n) :
    ∃ p : Path A n, unpack A p = xs := by
  refine ⟨(⟨xs.length,Nat.lt_succ_of_le fit⟩,fun i => xs[i.val]?.getD default),?_⟩
  apply List.ext_getElem
  · simp [unpack,Nat.min_eq_left fit]
  · intro i hi hj
    simp only [unpack,List.getElem_take,List.getElem_ofFn,List.getElem?_eq_getElem hj,Option.getD_some]

private theorem valid_path (a : Advice A n) (consistent : NoConflictingAnswers (verify A F a))
    (w : ParityAdviceAddress n) (tape : ParityAdviceTape n)
    (ok : CertifiedOutput (verify A F a) (boundedParityDecision n w tape) true) :
    ∃ p : Path A n, checkTranscript (verify A F a) (boundedParityDecision n w tape) (unpack A p) = some true := by
  obtain ⟨xs,h⟩ := ok
  have fit := (checked_transcript_length _ consistent _ _ h).trans_le (path_bound w tape _)
  obtain ⟨p,e⟩ := pack_path A xs fit
  exact ⟨p,by rw [e]; exact h⟩

private theorem unpack_quantifiers {U W D R : Type} {k : Nat}
    (test : U → D → Bool → W → Bool) (target : D) (b : Bool)
    (ok : U → Fin k → R → Bool) :
    (∃ u : U × W × (Fin k → R), ∀ v : D × W × W,
      (test u.1 target b u.2.1 && (List.finRange k).all (fun j => ok u.1 j (u.2.2 j)) &&
        !(test u.1 v.1 true v.2.1 && test u.1 v.1 false v.2.2)) = true) ↔
    ∃ a, NoConflictingAnswers (test a) ∧ (∃ p, test a target b p = true) ∧
      ∀ j, ∃ path, ok a j path = true := by
  have neg (v : Bool) : (!v) = true ↔ v = false := by cases v <;> decide
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,neg]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨⟨cert,runs⟩,_⟩ := h (target,u.2.1,u.2.1)
    refine ⟨u.1,?_,⟨u.2.1,cert⟩,fun j => ⟨_,runs j⟩⟩
    intro addr y z hy
    have e := (h (addr,y,z)).2
    simpa only [hy,Bool.true_and] using e
  · rintro ⟨a,consistent,⟨p,t⟩,allRuns⟩
    choose path valid using allRuns
    refine ⟨(a,p,path),fun v => ⟨⟨t,valid⟩,?_⟩⟩
    change (test a v.1 true v.2.1 && test a v.1 false v.2.2) = false
    cases e : test a v.1 true v.2.1 with
    | false => rfl
    | true => exact consistent _ _ _ e

theorem exists_forall (tapes : Fin (rounds A n) → ParityAdviceTape n) (w : ParityAdviceAddress n) (b : Bool) :
    (∃ u, ∀ v, passes A F tapes w b u v = true) ↔ Checked A F tapes w b := by
  let test := verify A F (length := n)
  let ok (a : Advice A n) (j : Fin (rounds A n)) (p : Path A n) :=
    checkTranscript (test a) (boundedParityDecision n w (tapes j)) (unpack A p) == some true
  refine (unpack_quantifiers test w b ok).trans ?_
  apply exists_congr
  intro a
  apply and_congr_right
  intro consistent
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨unpack A p,eq_of_beq hp⟩
  · intro h
    obtain ⟨p,hp⟩ := valid_path A F a consistent w (tapes j) h
    exact ⟨p,beq_iff_eq.mpr hp⟩

private theorem path_size (m : Nat) :
    Fintype.card (Path A m) ≤ 2 ^ (wordParityQueryCountBound m * (2 + proofBits A m)) := by
  let q := wordParityQueryCountBound m
  simp only [Path,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,proof_size]
  calc
    _ ≤ 2^q * (2 * 2^proofBits A m)^q :=
      Nat.mul_le_mul_right _ (show q+1 ≤ 2^q from Nat.lt_two_pow_self)
    _ = _ := by
      rw [show 2 * 2^proofBits A m = 2^(1 + proofBits A m) by rw [pow_add,pow_one],← pow_mul,← pow_add]
      congr 1
      dsimp only [q]
      ring

theorem claim_size (m : Nat) : Fintype.card (Claim A m) ≤ 2 ^ claimBits A m := by
  unfold Claim
  rw [Fintype.card_prod,Fintype.card_prod,proof_size,Fintype.card_fun,Fintype.card_fin,
    claimBits,pow_add,pow_add,Nat.mul_assoc,Nat.mul_comm (rounds A m),pow_mul]
  exact Nat.mul_le_mul (advice_size A m) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (path_size A m) _))

theorem challenge_size (m : Nat) : Fintype.card (Challenge A m) ≤ 2 ^ challengeBits A m := by
  unfold Challenge
  rw [Fintype.card_prod,Fintype.card_prod,proof_size,challengeBits,pow_add,two_mul,pow_add 2 (proofBits A m)]
  exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans_eq (bounded_word_card (wordParityQueryLengthBound m)))

theorem two_blocks (hA : Accurate A) (m : Nat) :
    ∃ tapes : Fin (rounds A m) → ParityAdviceTape m, TwoBlocks A F m tapes := by
  obtain ⟨tapes,h⟩ := fixed_checker A F hA m
  refine ⟨tapes,fun w hw b => ⟨(exists_forall A F tapes w b).trans (h w hw b),?_⟩⟩
  have e := not_congr ((exists_forall A F tapes w (!b)).trans (h w hw (!b)))
  have flip (x y : Bool) : (!x) ≠ y ↔ x = y := by cases x <;> cases y <;> decide
  simpa only [not_exists,not_forall,Bool.not_eq_true,flip] using e

theorem parity_two_blocks (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ B : PolynomialSATBatchDecision, Accurate B ∧ ∀ (fields : ∀ m, FieldEncoding m) (m : Nat),
      ∃ tapes : Fin (rounds B m) → ParityAdviceTape m, TwoBlocks B fields m tapes := by
  obtain ⟨B,hB,_⟩ := parity_advice h
  exact ⟨B,hB,fun f => two_blocks B f hB⟩

end NPOracle.TodaExistential.Timed.PaddedBatch
