import Theoretical.Hierarchy.H2.H2Closure
import Theoretical.Hierarchy.H2.H2CertifiedCheck

/-! Screening candidate tables before replay. The public string selects
a filter and the checker coins. Merlin can supply a different table on
each input. The soundness bound is simultaneous over inputs and tables. -/

namespace NPOracle.H2Lowness

open Polynomial BitOracleTime BitOracleReplay BitEmit SATQueryCertificate
  RawSATBatch OracleDecision TodaExistential.Timed BitOracleCount BinaryResidue
  RawParityWitnessVerifierTM
open AdaptiveSATBlocks (readPair readTable)

/-- A polynomial-time filter. Every filter setting retains some exact table.
For each length one setting rejects all tables with conflicting answers.
No requirement is imposed on the domain of a retained table. -/
structure AdviceScreen (P : AdviceTable) (O : List Bool → Prop) where
  bits : Polynomial Nat
  keep : (m : Nat) → Transcript (bits.eval m) → P.RowsAt m → Bool
  timed : ∀ {X : Type} {s : X → List Bool} {m : X → Nat}, Counts s m →
    ∀ (t : ∀ x, Transcript (bits.eval (m x))) (a : ∀ x, P.RowsAt (m x)),
      Writes s (fun x => List.ofFn (t x)) → Writes s (fun x => List.ofFn (a x)) →
      Tests s (fun x => keep (m x) (t x) (a x))
  retains : ∀ m t, ∃ a, keep m t a = true ∧ P.Exact O m a
  separates : ∀ m, ∃ t, ∀ a, keep m t a = true → SafeAdvice P m a

namespace CertifiedCheck
noncomputable section

variable {O : List Bool → Prop} (K : Checker O) (P : AdviceTable) (S : AdviceScreen P O)

private def reps (n : Nat) := n + P.length ((cap K).eval n) + 1
private def publicSize (n : Nat) := S.bits.eval ((cap K).eval n) + reps K P n * tapeSize K n
private def privateSize (n : Nat) :=
  P.length ((cap K).eval n) + reps K P n * proofSize K P n

private def screened (w : List Bool) (b : Bool) (t : Transcript (publicSize K P S w.length))
    (y : Transcript (privateSize K P w.length)) : Bool :=
  let n := w.length
  let m := (cap K).eval n
  let k := reps K P n
  let pub := readPair (m := S.bits.eval m) (n := k * tapeSize K n) t
  let prv := readPair (m := P.length m) (n := k * proofSize K P n) y
  S.keep m pub.1 prv.1 && (List.ofFn fun i : Fin k =>
    amplified K P false w b prv.1 (readTable pub.2 i) (readTable prv.2 i)).all id

private theorem screened_complete (w : List Bool) (t : Transcript (publicSize K P S w.length)) :
    ∃ y, screened K P S w (characteristic O w) t y = true := by
  let n := w.length
  let m := (cap K).eval n
  let pub := readPair (m := S.bits.eval m) (n := reps K P n * tapeSize K n) t
  obtain ⟨a, keep, ha⟩ := S.retains m pub.1
  choose z hz using fun i : Fin (reps K P n) =>
    exact_complete K P (w := w) le_rfl ha (readTable pub.2 i)
  obtain ⟨yp, hyp⟩ := table_onto_bits (reps K P n) (proofSize K P n) z
  obtain ⟨y, hy⟩ := pair_onto_bits (P.length m) (reps K P n * proofSize K P n) (a, yp)
  refine ⟨y, ?_⟩
  dsimp only [n, m] at hy
  simp only [screened, hy, Bool.and_eq_true]
  refine ⟨keep, List.all_eq_true.mpr ?_⟩
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact (congrArg (amplified K P false w (characteristic O w) a (readTable pub.2 i))
    (congrFun hyp i)).trans (hz i)

private def bad (n : Nat) (a : P.RowsAt ((cap K).eval n)) (w : List Bool)
    (e : w.length = n) (s : Transcript (tapeSize K n)) : Prop :=
  SafeAdvice P _ a ∧ ∃ y, amplified K P false w (!characteristic O w) (e.symm ▸ a)
    (e.symm ▸ s) y = true

private theorem bad_bound (n : Nat) (a : P.RowsAt ((cap K).eval n))
    (w : List Bool) (e : w.length = n) :
    2 * eventCount _ (bad K P n a w e) ≤ Fintype.card (Transcript (tapeSize K n)) := by
  subst n
  unfold bad
  by_cases ha : SafeAdvice P _ a
  · simp only [ha, true_and]
    exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans
      (safe_sound K P (w := w) (b := !characteristic O w) ha (by simp))
  · classical
    simp [ha, eventCount]

private theorem screened_sound (n : Nat) :
    ∃ t : Transcript (publicSize K P S n), ∀ (w : List Bool) (e : w.length = n) b y,
      screened K P S w b (e.symm ▸ t) y = true → b = characteristic O w := by
  let m := (cap K).eval n
  obtain ⟨d, hd⟩ := S.separates m
  let I := Transcript n × P.RowsAt m
  let fail (i : I) := bad K P n i.2 (List.ofFn i.1) List.length_ofFn
  have hsize : Fintype.card I < 2 ^ reps K P n := by
    simp only [I, AdviceTable.RowsAt, Transcript, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  obtain ⟨ts, hts⟩ := fixed_tapes_avoid (reps K P n) hsize fail
    (fun i => bad_bound K P n i.2 (List.ofFn i.1) List.length_ofFn)
  obtain ⟨r, hr⟩ := table_onto_bits _ _ ts
  obtain ⟨t, ht⟩ := pair_onto_bits _ _ (d, r)
  refine ⟨t, fun w e b y hy => ?_⟩
  subst n
  by_contra hne
  have eb : b = !characteristic O w := by
    revert hne; cases b <;> cases characteristic O w <;> decide
  subst b
  let prv := readPair (m := P.length m) (n := reps K P w.length * proofSize K P w.length) y
  simp only [screened, ht, Bool.and_eq_true] at hy
  obtain ⟨i, hi⟩ := hts (w.get, prv.1)
  apply hi
  have hcast : ∀ (u : List Bool) (e : u.length = w.length), u = w →
      bad K P w.length prv.1 u e (ts i) = bad K P w.length prv.1 w rfl (ts i) := by
    rintro _ _ rfl; rfl
  unfold fail
  rw [hcast _ _ (List.ofFn_get w)]
  refine ⟨hd _ hy.1, readTable prv.2 i, ?_⟩
  have h := List.all_eq_true.mp hy.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact (congrArg (fun z => amplified K P false w (!characteristic O w) prv.1 z (readTable prv.2 i))
    (congrFun hr i).symm).trans h

private theorem screened_writer {X : Type} {s : X → List Bool} (w : X → List Bool) (b : X → Bool)
    (t : ∀ x, Transcript (publicSize K P S (w x).length))
    (y : ∀ x, Transcript (privateSize K P (w x).length))
    (hw : Writes s w) (hb : Tests s b)
    (ht : Writes s (fun x => List.ofFn (t x))) (hy : Writes s (fun x => List.ofFn (y x))) :
    Tests s (fun x => screened K P S (w x) (b x) (t x) (y x)) := by
  let k := fun x => reps K P (w x).length
  have hm := hw.length.eval (cap K)
  have hT := hw.length.eval K.time
  have hl := (hm.add (Counts.constant _ 1)).mul (hm.eval P.advice)
  have hk : Counts s k := (hw.length.add hl).add (Counts.constant _ 1)
  obtain ⟨hr, hp⟩ := fgm_counts (hw.length.eval K.coins)
    (hT.add (hT.mul (hm.eval P.proofSize)))
  obtain ⟨hd, hs⟩ := Writes.blocks (n := fun x => k x * tapeSize K (w x).length) (hm.eval S.bits) ht
  obtain ⟨ha, he⟩ := Writes.blocks (n := fun x => k x * proofSize K P (w x).length) hl hy
  have col := Counts.column s k
  have r := Writes.subrow (m := fun z : Rows k => k z.1) (hr.row k) (hs.row k) (fun z => z.2) col
  have z := Writes.subrow (m := fun z : Rows k => k z.1) (hp.row k) (he.row k) (fun z => z.2) col
  exact (S.timed hm _ _ hd ha).and (Tests.allBits hk _
    (amplified_writer K P (hm.row k) false (hw.row k) (hb.row k) _ (ha.row k) _ r _ z))

include K S in
theorem screened_covering :
    ∃ R : AdviceTable, R.Correct O ∧ ShiftBatch.Covering R O := by
  have hn := (Writes.input (id : List Bool → List Bool)).length
  have hm := hn.eval (cap K)
  have hT := hn.eval K.time
  have hl := (hm.add (Counts.constant _ 1)).mul (hm.eval P.advice)
  obtain ⟨hr, hp⟩ := fgm_counts (hn.eval K.coins) (hT.add (hT.mul (hm.eval P.proofSize)))
  have hk := (hn.add hl).add (Counts.constant _ 1)
  exact ShiftBatch.covering_of_tests (d := publicSize K P S) (k := privateSize K P)
    ((hm.eval S.bits).add (hk.mul hr)) (hl.add (hk.mul hp)) (screened K P S)
    (screened_writer K P S) (screened_complete K P S) (screened_sound K P S)

end
end CertifiedCheck

theorem checkable_screen_low {O : List Bool → Prop} {P : AdviceTable}
    (hchk : UniformCheckable O) (S : AdviceScreen P O) : LowForSigmaTwo O := by
  obtain ⟨K⟩ := CertifiedCheck.checker_exists hchk
  obtain ⟨R, ok, cov⟩ := CertifiedCheck.screened_covering K P S
  exact covering_low_sigma_two ok cov

/-- A list of conflict tests can exclude many tables at once. Each entry
is an address and two certificates. The list may depend on the length
bound but must work simultaneously for every candidate table. -/
def ShortConflictList (P : AdviceTable) : Prop :=
  ∃ k : Polynomial Nat, ∀ m, ∃ tests : Fin (k.eval m) → Transcript (UniformCheck.refuterBits P m),
    ∀ a, (∀ i, UniformCheck.noConflict P m a (tests i) = true) → SafeAdvice P m a

theorem screen_of_short_list {O : List Bool → Prop} {P : AdviceTable}
    (ok : P.Correct O) (short : ShortConflictList P) : Nonempty (AdviceScreen P O) := by
  obtain ⟨k, hk⟩ := short
  let d (m : Nat) := k.eval m * UniformCheck.refuterBits P m
  let n := (Writes.input (id : List Bool → List Bool)).length
  have p := n.eval P.proofSize
  obtain ⟨D, hD⟩ := unary_bound (f := d)
    ((n.eval k).mul ((n.add (Counts.constant _ 1)).add (p.add p)))
  let keep (m : Nat) (t : Transcript (D.eval m)) (a : P.RowsAt m) :=
    (List.ofFn fun i : Fin (k.eval m) =>
      UniformCheck.noConflict P m a (readTable (padCoinPrefix (hD m) t) i)).all id
  refine ⟨⟨D, keep, ?_, ?_, ?_⟩⟩
  · intro X s m hm t a ht ha
    let cnt := fun x => k.eval (m x)
    have hc := hm.eval k
    have hp := hm.eval P.proofSize
    have hr := (hm.add (Counts.constant _ 1)).add (hp.add hp)
    have hprefix := prefix_writer (hc.mul hr) (fun x => hD (m x)) t ht
    have htest := Writes.subrow (m := fun z : Rows cnt => cnt z.1)
      (hr.row cnt) (hprefix.row cnt) (fun z => z.2) (Counts.column s cnt)
    exact Tests.allBits hc _ (UniformCheck.challenge_writer P (hm.row cnt) _ (ha.row cnt) _ htest)
  · intro m t
    obtain ⟨a, ha⟩ := AdviceTable.exists_exact ok m
    refine ⟨a, List.all_eq_true.mpr ?_, ha⟩
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (UniformCheck.noConflict_iff P m a).mpr ha.strong _
  · intro m
    obtain ⟨tests, valid⟩ := hk m
    obtain ⟨l, hl⟩ := table_onto_bits _ _ tests
    obtain ⟨t, ht⟩ := prefix_onto (hD m) l
    refine ⟨t, fun a ha => valid a fun i => ?_⟩
    have h := List.all_eq_true.mp ha _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa only [id_eq, ht, hl] using h

theorem checkable_short_conflicts_low {O : List Bool → Prop} {P : AdviceTable}
    (hchk : UniformCheckable O) (ok : P.Correct O) (short : ShortConflictList P) :
    LowForSigmaTwo O := by
  obtain ⟨S⟩ := screen_of_short_list ok short
  exact checkable_screen_low hchk S

/-- At each individual input length the verifier has only polynomially many
distinct behaviours on candidate advice. The entire padded table can still
have exponentially many behaviours. The tags need not be computable. -/
def FewLocalRows (P : AdviceTable) : Prop :=
  ∃ k : Polynomial Nat, ∀ m, ∃ tag : Fin (m + 1) → P.RowsAt m → Fin (k.eval m),
    ∀ j a a', tag j a = tag j a' → ∀ w : List Bool, w.length = j.val →
      ∀ b e, P.check m a w b e = P.check m a' w b e

theorem short_list_of_few_local_rows {P : AdviceTable} (h : FewLocalRows P) :
    ShortConflictList P := by
  classical
  obtain ⟨k, hk⟩ := h
  refine ⟨(X + 1) * k, fun m => ?_⟩
  obtain ⟨tag, same⟩ := hk m
  let word (v : Transcript (UniformCheck.refuterBits P m)) :=
    PaddedBatch.Decode.address m (readPair (m := m + 1)
      (n := P.proofSize.eval m + P.proofSize.eval m) v).1
  let len (v : Transcript (UniformCheck.refuterBits P m)) : Fin (m + 1) :=
    ⟨(word v).val.length, Nat.lt_succ_of_le (word v).property⟩
  let I := Fin (m + 1) × Fin (k.eval m)
  let fails (i : I) (v : Transcript (UniformCheck.refuterBits P m)) :=
    len v = i.1 ∧ ∃ a, tag i.1 a = i.2 ∧ UniformCheck.noConflict P m a v ≠ true
  have select (i : I) : ∃ v, (∃ u, fails i u) → fails i v := by
    by_cases h : ∃ u, fails i u
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => false, fun h' => (h h').elim⟩
  choose test valid using select
  have hsize : ((X + 1) * k).eval m = (m + 1) * k.eval m := by simp
  rw [hsize]
  refine ⟨fun j => test (finProdFinEquiv.symm j), fun a pass => ?_⟩
  apply (UniformCheck.noConflict_iff P m a).mp
  intro v
  by_contra hf
  let i : I := (len v, tag (len v) a)
  obtain ⟨he, a', ht, hbad⟩ := valid i ⟨v, rfl, a, rfl, hf⟩
  have hp := pass (finProdFinEquiv i)
  simp only [Equiv.symm_apply_apply] at hp
  have eq := same i.1 a' a ht (word (test i)).val (congrArg Fin.val he)
  apply hbad
  unfold UniformCheck.noConflict at hp ⊢
  dsimp only [word] at eq
  simpa only [eq] using hp

theorem checkable_few_local_rows_low {O : List Bool → Prop} {P : AdviceTable}
    (hchk : UniformCheckable O) (ok : P.Correct O) (few : FewLocalRows P) :
    LowForSigmaTwo O :=
  checkable_short_conflicts_low hchk ok (short_list_of_few_local_rows few)

end NPOracle.H2Lowness

namespace NPOracle.H2Closure

open BitOracleTime BitOracleCount RawSATBatch TodaExistential.Timed H2Lowness

/-- A screen for parity alone suffices for the second-level collapse.
There is no lowness assumption on any other checkable language. -/
theorem h2_collapse_of_parity_screen {P : AdviceTable}
    (h : InBPPNPBatch parityLanguage) (S : AdviceScreen P parityLanguage) : H2Collapse :=
  h2_collapse_of_lower h fun _ hl =>
    checkable_screen_low parity_uniform_checkable S _ (ph_in_sigma_two_oracle_parity hl)

theorem h2_collapse_of_short_conflicts {P : AdviceTable}
    (h : InBPPNPBatch parityLanguage) (ok : P.Correct parityLanguage)
    (short : ShortConflictList P) : H2Collapse := by
  obtain ⟨S⟩ := screen_of_short_list ok short
  exact h2_collapse_of_parity_screen h S

end NPOracle.H2Closure
