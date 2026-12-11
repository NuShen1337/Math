import Theoretical.Hierarchy.H2.H2Page18Claim
import Theoretical.Hierarchy.H2.H2CheckedSimulation
import Theoretical.Hierarchy.H2.H2ParityTally

namespace NPOracle.H2Lowness.Page18

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed RawParityWitnessVerifierTM BinaryResidue
open AdaptiveSATBlocks (readPair readTable)

noncomputable section

open CertifiedCheck ParityFilter
variable {O : List Bool → Prop} (K : Checker O) (P : AdviceTable)

private def size (n : Nat) := P.length (bound K n)

/-- Encode the input bound in the word length. Only the prefix of the
word is used for advice. This also defines the test on malformed words. -/
def pack (n : Nat) (a : P.RowsAt (bound K n)) :=
  List.ofFn a ++ List.replicate (code n (size K P n) - size K P n) false

private def row (n : Nat) (w : List Bool) : P.RowsAt (bound K n) :=
  fun i => w[i.val]?.getD false

def checked (w : List Bool) :=
  let n := left w.length
  ∀ u, ∃ z, audit K P n (row K P n w) u z = true

private theorem pack_length (n : Nat) (a : P.RowsAt (bound K n)) :
    (pack K P n a).length = code n (size K P n) := by
  have le : size K P n ≤ code n (size K P n) := by
    unfold code
    have h (x : Nat) : x ≤ x * x := Nat.le_mul_self _
    exact (Nat.le_add_left _ _).trans ((h _).trans (Nat.le_add_right _ _))
  simp only [pack, List.length_append, List.length_ofFn, List.length_replicate]
  exact Nat.add_sub_of_le le

theorem checked_iff (n : Nat) (a : P.RowsAt (bound K n)) :
    checked K P (pack K P n a) ↔ ∀ u, ∃ z, audit K P n a u z = true := by
  have read : row K P n (pack K P n a) = a := by
    funext i
    simp only [row, pack, List.getElem?_append_left (by simp : i.val <
      (List.ofFn a).length), List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  unfold checked
  rw [pack_length, left_code]
  dsimp only
  rw [read]

private theorem lengths {X : Type} {s : X → List Bool} {n : X → Nat} (hn : Counts s n) :
    Counts s (fun x => size K P (n x)) ∧
      Counts s (fun x => code (n x) (size K P (n x))) := by
  have hm := (sizes K P hn).1
  have hl := (hm.add (Counts.constant _ 1)).mul (hm.eval P.advice)
  have ht := hn.add hl
  exact ⟨hl, (ht.mul ht).add hn⟩

private theorem pack_writer {X : Type} {s : X → List Bool} {n : X → Nat} (hn : Counts s n)
    (a : ∀ x, P.RowsAt (bound K (n x))) (ha : Writes s (fun x => List.ofFn (a x))) :
    Writes s (fun x => pack K P (n x) (a x)) := by
  obtain ⟨hl, hc⟩ := lengths K P hn
  exact ha.append (BitOracleReplay.Batch.false_writer (hc.sub hl))

/-- Totality of the certified checker is a uniform Π₂ condition. -/
theorem checked_pi_two : InPiTwo (checked K P) := by
  have hn := (decode_counts (Writes.input (id : List Bool → List Bool)).length).1
  obtain ⟨_, hu, hz⟩ := sizes K P hn
  refine UniformTwo.padded (p := fun n => challenge K P (left n))
    (q := fun n => response K P (left n)) hu hz
    (fun w u z => !audit K P (left w.length) (row K P _ w) u z) ?_ ?_
  · intro X s w u z hw hu hz
    let N x := left (w x).length
    have hi := (decode_counts hw.length).1
    have ha : Writes s (fun x => List.ofFn (row K P (N x) (w x))) := by
      apply Writes.digits (lengths K P hi).1
      exact (hw.row (fun x => size K P (N x))).bit (Counts.column _ _)
    exact (audit_writer K P hi _ ha u hu z hz).not
  · intro w
    simp only [checked, not_forall, not_exists, Bool.not_eq_true, Bool.not_eq_true']

/-- A row with an invalid first block can be challenged directly.
For a valid block, coverage must come from the row itself. Only one
valid exact row is required at each length. -/
theorem covering_of_guard {L : List Bool → Prop} (hL : InSigmaTwo L)
    (find : ∀ n, ∃ a, L (pack K P n a) ∧ P.Exact O (bound K n) a)
    (covers : ∀ n a, L (pack K P n a) →
      ∀ w : List Bool, w.length = n → ∃ e, P.check (bound K n) a w (characteristic O w) e = true) :
    ∃ R : AdviceTable, R.Correct O ∧ ShiftBatch.Covering R O := by
  obtain ⟨D⟩ := twoBlock hL
  let d n := code n (size K P n)
  let p n := size K P n + D.p.eval (d n)
  let q n := D.q.eval (d n) + P.proofSize.eval (bound K n)
  let fit (n : Nat) (a : P.RowsAt (bound K n)) : (pack K P n a).length ≤ d n :=
    (pack_length K P n a).le
  let test (w : List Bool) (b : Bool) (t : Transcript (p w.length)) (y : Transcript (q w.length)) :=
    let n := w.length
    let i := readPair (m := size K P n) (n := D.p.eval (d n)) t
    let j := readPair (m := D.q.eval (d n)) (n := P.proofSize.eval (bound K n)) y
    !(D.run (pack K P n i.1) (fit n i.1) i.2 j.1) || P.check (bound K n) i.1 w b j.2
  have hn := (Writes.input (id : List Bool → List Bool)).length
  obtain ⟨hl,hd⟩ := lengths K P hn
  have hm := (sizes K P hn).1
  refine ShiftBatch.covering_of_tests (d := p) (k := q) (hl.add (hd.eval D.p))
    ((hd.eval D.q).add (hm.eval P.proofSize)) test ?_ ?_ ?_
  · intro X s w b t y hw hb ht hy
    have hi := hw.length
    obtain ⟨hs, hc⟩ := lengths K P hi
    have hr := (sizes K P hi).1
    obtain ⟨ha, hu⟩ := Writes.blocks (n := fun x => D.p.eval (d (w x).length)) hs ht
    obtain ⟨hv, he⟩ := Writes.blocks (n := fun x => P.proofSize.eval (bound K (w x).length))
      (hc.eval D.q) hy
    have guard := D.writer (pack_writer K P hi _ ha) (fun x => fit _ _) _ _ hu hv
    exact guard.not.or (P.check_writer hr _ ha hw hb _ he)
  · intro w t
    let n := w.length
    let i := readPair (m := size K P n) (n := D.p.eval (d n)) t
    by_cases good : L (pack K P n i.1)
    · obtain ⟨e,he⟩ := covers n i.1 good w rfl
      obtain ⟨y,hy⟩ := pair_onto_bits (D.q.eval (d n)) (P.proofSize.eval (bound K n))
        (fun _ => false,e)
      refine ⟨y, ?_⟩
      simp only [test, hy, Bool.or_eq_true]
      exact .inr he
    · have fail := mt (D.works _ (fit n i.1)).mpr good
      obtain ⟨v,hv⟩ := not_forall.mp (not_exists.mp fail i.2)
      obtain ⟨y,hy⟩ := pair_onto_bits (D.q.eval (d n)) (P.proofSize.eval (bound K n))
        (v,fun _ => false)
      refine ⟨y, ?_⟩
      simp only [test, hy, Bool.or_eq_true, Bool.not_eq_true']
      exact .inl (Bool.eq_false_iff.mpr hv)
  · intro n
    obtain ⟨a,good,ha⟩ := find n
    obtain ⟨u,hu⟩ := (D.works _ (fit n a)).mp good
    obtain ⟨t,ht⟩ := pair_onto_bits (size K P n) (D.p.eval (d n)) (a,u)
    refine ⟨t,fun w e b y h => ?_⟩
    subst n
    simp only [test, ht, hu, Bool.not_true, Bool.false_or] at h
    exact (ha _ (Nat.le_add_right w.length _) _).mp ⟨_,h⟩

/-- The existing Π₂ checker test gives the exact guard needed above
whenever it has a Σ₂ implementation. -/
theorem covering_of_checked (ok : P.Correct O) (h : InSigmaTwo (checked K P)) :
    ∃ R : AdviceTable, R.Correct O ∧ ShiftBatch.Covering R O := by
  apply covering_of_guard K P h
  · intro n
    obtain ⟨a,ha⟩ := AdviceTable.exists_exact ok (bound K n)
    exact ⟨a,(checked_iff K P n a).mpr (audit_complete K P ha),ha⟩
  · intro n a good w e
    exact (audit_exact K P ((checked_iff K P n a).mp good) w e.le _).mpr rfl

/-- For any checkable language, a second-level collapse suffices to
choose a representation for which the intended page 18 claim holds. -/
theorem claim_of_collapse (check : UniformCheckable O) (advice : TwoSidedAdvice O)
    (collapse : InSigmaTwo = InPiTwo) :
    ∃ Q : AdviceTable, Q.Correct O ∧ AK02Page18Claim Q O := by
  obtain ⟨K⟩ := checker_exists check
  obtain ⟨Q,ok⟩ := AdviceTable.obtain_table advice
  have h : InSigmaTwo (checked K Q) := by
    rw [collapse]
    exact checked_pi_two K Q
  obtain ⟨R,hR,cover⟩ := covering_of_checked K Q ok h
  exact ⟨R,hR,claim_of_covering _ cover⟩

end
end NPOracle.H2Lowness.Page18

namespace NPOracle.H2Closure

open TodaExistential.Timed BitOracleCount H2Lowness H2Lowness.Page18

/-- Even the existential choice of an advice verifier in the page 18
claim suffices for H2. Conversely H2 supplies such a verifier. -/
theorem parity_page18_iff (h : InBPPNPBatch parityLanguage) :
    (∃ P : AdviceTable, P.Correct parityLanguage ∧ AK02Page18Claim P parityLanguage) ↔
      H2Collapse := by
  constructor
  · rintro ⟨P,ok,claim⟩
    exact h2_collapse_of_lower h fun _ hl =>
      claim_low P ok claim _ (ph_in_sigma_two_oracle_parity hl)
  · intro hc
    exact claim_of_collapse parity_uniform_checkable (PaddedBatch.Uniform.two_sided h) hc.2.1

theorem parity_total_iff (h : InBPPNPBatch parityLanguage) :
    InNPMVtPoly parityLanguage ↔ H2Collapse :=
  (claim_iff_total parity_uniform_checkable).symm.trans (parity_page18_iff h)

/-- This version keeps the input table fixed. It asks for a uniform
Σ₂ test of the checker audit, including its coverage condition. -/
theorem parity_checked_iff (h : InBPPNPBatch parityLanguage)
    (K : CertifiedCheck.Checker parityLanguage)
    (P : AdviceTable) (ok : P.Correct parityLanguage) :
    InSigmaTwo (checked K P) ↔ H2Collapse := by
  constructor
  · intro hg
    obtain ⟨R,hR,cover⟩ := covering_of_checked K P ok hg
    exact (parity_page18_iff h).mp ⟨R,hR,claim_of_covering R cover⟩
  · intro hc
    rw [hc.2.1]
    exact checked_pi_two K P

end NPOracle.H2Closure
