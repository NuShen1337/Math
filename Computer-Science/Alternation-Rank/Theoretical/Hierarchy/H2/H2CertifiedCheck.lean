import Theoretical.Hierarchy.H2.H2Lowness
import Theoretical.Rank.KrentelReplay

/-! Two uses of a certified checker. An exact output gives soundness for
partial single-valued tables. Allowing BUG instead gives completeness
for total tables, including those with conflicting answers. -/

namespace NPOracle.H2Lowness

open Polynomial BitOracleTime BitOracleReplay BitEmit SATQueryCertificate
  RawSATBatch OracleDecision TodaExistential.Timed BitOracleCount BinaryResidue
open BitQuerySubstitution (Returns)
open AdaptiveSATBlocks (readPair readTable)

namespace CertifiedCheck

noncomputable section

structure Checker (O : List Bool → Prop) where
  M : Machine
  coins : Polynomial Nat
  time : Polynomial Nat
  halts : ∀ A w (r : Transcript (coins.eval (List.length w))),
    ∃ out : Option Bool, Returns M A (beforeInput w r) out.toList (time.eval w.length)
  honest : ∀ w : List Bool,
    3 * eventCount (Transcript (coins.eval w.length)) (fun r =>
      ¬ Returns M (characteristic O) (beforeInput w r) [characteristic O w] (time.eval w.length)) ≤
      Fintype.card (Transcript (coins.eval w.length))
  wrong : ∀ A (w : List Bool),
    3 * eventCount (Transcript (coins.eval w.length)) (fun r =>
      Returns M A (beforeInput w r) [!characteristic O w] (time.eval w.length)) ≤
      Fintype.card (Transcript (coins.eval w.length))

theorem checker_exists {O : List Bool → Prop} (h : UniformCheckable O) : Nonempty (Checker O) := by
  obtain ⟨M, c, t, hh, hc, hs⟩ := h
  exact ⟨⟨M, c, t, hh, hc, hs⟩⟩

variable {O : List Bool → Prop} (Ck : Checker O) (P : AdviceTable)

def cap : Polynomial Nat :=
  2 * X + 1 + Ck.coins + Ck.time * C (BitOracleRepeat.growth Ck.M)

def sizeAt (n m : Nat) := Ck.time.eval n + Ck.time.eval n * P.proofSize.eval m

def size (n : Nat) := sizeAt Ck P n ((cap Ck).eval n)

def trial {m : Nat} (bug : Bool) (w : List Bool) (b : Bool) (a : P.RowsAt m)
    (r : Transcript (Ck.coins.eval w.length)) (y : Transcript (sizeAt Ck P w.length m)) : Bool :=
  let T := Ck.time.eval w.length
  let inp := beforeInput w r
  let z := readPair (m := T) (n := T * P.proofSize.eval m) y
  let out := ((replay Ck.M inp (List.ofFn z.1)).stk Ck.M.base.k₁).map Ck.M.outputAlphabet
  traceCertified Ck.M P m a T inp z.1 z.2 &&
    (decide (out = [b]) || (bug && decide (out = [])))

theorem trial_writer {X : Type} {s w : X → List Bool} {b : X → Bool}
    {m : X → Nat} (hm : Counts s m) (bug : Bool) (hw : Writes s w) (hb : Tests s b)
    (a : ∀ x, P.RowsAt (m x)) (ha : Writes s (fun x => List.ofFn (a x)))
    (r : ∀ x, Transcript (Ck.coins.eval (w x).length)) (hr : Writes s (fun x => List.ofFn (r x)))
    (y : ∀ x, Transcript (sizeAt Ck P (w x).length (m x))) (hy : Writes s (fun x => List.ofFn (y x))) :
    Tests s (fun x => trial Ck P bug (w x) (b x) (a x) (r x) (y x)) := by
  have ht := hw.length.eval Ck.time
  obtain ⟨hans, hev⟩ := Writes.blocks
    (n := fun x => Ck.time.eval (w x).length * P.proofSize.eval (m x)) ht hy
  have hc := traceCertified_writer Ck.M P hm a ha ht (hw.pair hr) _ hans _ hev
  have hout := full_writer Ck.M (hw.pair hr) hans
  exact hc.and ((hout.equalWord hb).or ((Tests.fixed s bug).and (hout.equalWord (Writes.fixed s []))))

variable {w : List Bool} {m : Nat} {a : P.RowsAt m}
  {r : Transcript (Ck.coins.eval w.length)} {A : List Bool → Bool}
  {out : List Bool} {bug b : Bool}

private theorem realise (hcap : (cap Ck).eval w.length ≤ m)
    (cover : ∀ q : List Bool, q.length ≤ m →
      ∃ e, P.check _ a q (A q) e = true)
    (run : Returns Ck.M A (beforeInput w r) out (Ck.time.eval w.length))
    (accept : out = [b] ∨ bug = true ∧ out = []) :
    ∃ y, trial Ck P bug w b a r y = true := by
  obtain ⟨d, ran, stop, hout⟩ := run
  obtain ⟨qs, k, hk, tr⟩ := TraceWithin.of_run Ck.M.queryAt ran
  have query (q : List Bool) (hq : q ∈ qs) : ∃ e, P.check _ a q (A q) e = true := by
    apply cover q
    refine le_trans ?_ hcap
    have h := query_len_le_of_trace tr hq
    have hmul := Nat.mul_le_mul_right (BitOracleRepeat.growth Ck.M) hk
    simp only [beforeInput, frame, List.length_append, ThresholdEncoding.unary_length,
      List.length_ofFn, cap, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, eval_C] at h ⊢
    omega
  obtain ⟨ans, ev, cert, he⟩ := traceCertified_honest tr hk stop query
  obtain ⟨y, hy⟩ := pair_onto_bits _ _ (ans, ev)
  refine ⟨y, ?_⟩
  simpa only [trial, hy, cert, he, hout, Bool.and_eq_true, Bool.or_eq_true, true_and,
    decide_eq_true_eq] using accept

private theorem readback
    (agree : ∀ q bit e, P.check _ a q bit e = true → bit = A q)
    (run : Returns Ck.M A (beforeInput w r) out (Ck.time.eval w.length))
    (acc : ∃ y, trial Ck P bug w b a r y = true) :
    out = [b] ∨ bug = true ∧ out = [] := by
  obtain ⟨d, ran, stop, hout⟩ := run
  obtain ⟨qs, k, hk, tr⟩ := TraceWithin.of_run Ck.M.queryAt ran
  obtain ⟨y, hy⟩ := acc
  simp only [trial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hy
  rw [traceCertified_agrees tr hk stop agree hy.1, hout] at hy
  exact hy.2

def amplified {m : Nat} (bug : Bool) (w : List Bool) (b : Bool) (a : P.RowsAt m) :=
  fgmTest _ _ (trial Ck P bug w b a)

private theorem amplify_yes {c p : Nat} (f : Transcript c → Transcript p → Bool)
    (h : 3 * eventCount (Transcript c) (fun r => ¬ ∃ y, f r y = true) ≤ Fintype.card (Transcript c)) :
    ∀ r, ∃ y, fgmTest c p f r y = true := by
  classical
  apply (fgmTest_correct f true ?_).1 rfl
  simpa using h

private theorem amplify_no {c p : Nat} (f : Transcript c → Transcript p → Bool)
    (h : 3 * eventCount (Transcript c) (fun r => ∃ y, f r y = true) ≤ Fintype.card (Transcript c)) :
    4 * eventCount (Transcript (fgmCoins c)) (fun r => ∃ y, fgmTest c p f r y = true) ≤
      Fintype.card (Transcript (fgmCoins c)) := by
  classical
  apply (fgmTest_correct f false ?_).2 rfl
  simpa using h

/-- Completeness at an exact row requires no claim about arbitrary safe rows. -/
theorem exact_complete (hcap : (cap Ck).eval w.length ≤ m) (ha : P.Exact O _ a) :
    ∀ s, ∃ z, amplified Ck P false w (characteristic O w) a s z = true := by
  apply amplify_yes
  refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)).trans (Ck.honest w)
  intro run
  exact hr (realise Ck P hcap (fun q hq => (ha q hq _).mpr rfl) run (.inl rfl))

/-- On every safe row, even one with holes, the accepted replays agree
with one total oracle. This gives only the soundness half of the claim. -/
theorem safe_sound (ha : SafeAdvice P _ a) (hb : b ≠ characteristic O w) :
    4 * eventCount _ (fun s => ∃ z, amplified Ck P false w b a s z = true) ≤
      Fintype.card (Transcript (fgmCoins (Ck.coins.eval w.length))) := by
  apply amplify_no
  let F := completedAnswer (P.check _ a)
  refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)).trans (Ck.wrong F w)
  obtain ⟨o, run⟩ := Ck.halts F w r
  have h := readback Ck P (fun _ _ _ h => (completed_answer_agrees _ ha h).symm) run hr
  have e : b = !characteristic O w := by
    revert hb; cases b <;> cases characteristic O w <;> decide
  rw [h.resolve_right (by simp), e] at run
  exact run

/-- When BUG is allowed, every total row supports the true bit. Pick one
certified answer per query before drawing the coins, even on conflicting rows. -/
theorem total_complete (hcap : (cap Ck).eval w.length ≤ m)
    (ht : ∀ q : List Bool, q.length ≤ m → ∃ bit e, P.check _ a q bit e = true) :
    ∀ s, ∃ z, amplified Ck P true w (characteristic O w) a s z = true := by
  classical
  apply amplify_yes
  let F := completedAnswer (P.check _ a)
  have cov : ∀ q : List Bool, q.length ≤ m → ∃ e, P.check _ a q (F q) e = true := by
    intro q hq
    by_cases h : ∃ e, P.check _ a q true e = true
    · simp [F, completedAnswer, h]
    · obtain ⟨bit, e, he⟩ := ht q hq
      cases bit
      · exact ⟨e, by simp [F, completedAnswer, h, he]⟩
      · exact (h ⟨e, he⟩).elim
  refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)).trans (Ck.wrong F w)
  obtain ⟨o, run⟩ := Ck.halts F w r
  by_contra hn
  apply hr
  apply realise Ck P hcap cov run
  have ne : o.toList ≠ [!characteristic O w] := fun eq => hn (eq ▸ run)
  cases o with
  | none => exact .inr ⟨rfl, rfl⟩
  | some b =>
    left
    revert ne
    cases b <;> cases characteristic O w <;> decide

theorem exact_sound (ha : P.Exact O _ a) (hb : b ≠ characteristic O w) :
    4 * eventCount _ (fun s => ∃ z, amplified Ck P true w b a s z = true) ≤
      Fintype.card (Transcript (fgmCoins (Ck.coins.eval w.length))) := by
  apply amplify_no
  refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)).trans (Ck.honest w)
  intro run
  have agr : ∀ q bit e, P.check _ a q bit e = true → bit = characteristic O q := by
    intro q bit e h
    by_cases fit : q.length ≤ m
    · exact (ha q fit bit).mp ⟨e, h⟩
    · simp [AdviceTable.check, fit] at h
  have h := readback Ck P agr run hr
  simp [Ne.symm hb] at h

theorem amplified_writer {X : Type} {s w : X → List Bool} {b : X → Bool}
    {m : X → Nat} (hm : Counts s m) (bug : Bool) (hw : Writes s w) (hb : Tests s b)
    (a : ∀ x, P.RowsAt (m x)) (ha : Writes s (fun x => List.ofFn (a x)))
    (t : ∀ x, Transcript (fgmCoins (Ck.coins.eval (w x).length)))
    (ht : Writes s (fun x => List.ofFn (t x)))
    (z : ∀ x, Transcript (fgmProof (Ck.coins.eval (w x).length) (sizeAt Ck P (w x).length (m x))))
    (hz : Writes s (fun x => List.ofFn (z x))) :
    Tests s (fun x => amplified Ck P bug (w x) (b x) (a x) (t x) (z x)) := by
  have hT := hw.length.eval Ck.time
  have hp : Counts s (fun x => sizeAt Ck P (w x).length (m x)) :=
    hT.add (hT.mul (hm.eval P.proofSize))
  apply fgmTest_writer (hw.length.eval Ck.coins) hp
    (fun x => trial Ck P bug (w x) (b x) (a x)) _ t ht z hz
  intro Y s' u r y hu hr hy
  exact trial_writer Ck P (hm.pull u hu) bug (hw.pull u hu) (hb.pull u hu) _ (ha.pull u hu) r hr y hy

def copies (n : Nat) := n + 1
def tapeSize (n : Nat) := fgmCoins (Ck.coins.eval n)
def proofSize (n : Nat) := fgmProof (Ck.coins.eval n) (size Ck P n)
def rowSize (n : Nat) := P.length ((cap Ck).eval n) + copies n * tapeSize Ck n

def repeated (w : List Bool) (b : Bool) (t : Transcript (rowSize Ck P w.length))
    (y : Transcript (copies w.length * proofSize Ck P w.length)) : Bool :=
  let sp := readPair (m := P.length ((cap Ck).eval w.length))
    (n := copies w.length * tapeSize Ck w.length) t
  (List.ofFn fun i : Fin (copies w.length) =>
    amplified Ck P true w b sp.1 (readTable sp.2 i) (readTable y i)).all id

theorem repeated_writer {X : Type} {s : X → List Bool} (w : X → List Bool) (b : X → Bool)
    (t : ∀ x, Transcript (rowSize Ck P (w x).length))
    (y : ∀ x, Transcript (copies (w x).length * proofSize Ck P (w x).length))
    (hw : Writes s w) (hb : Tests s b)
    (ht : Writes s (fun x => List.ofFn (t x))) (hy : Writes s (fun x => List.ofFn (y x))) :
    Tests s (fun x => repeated Ck P (w x) (b x) (t x) (y x)) := by
  let k := fun x => copies (w x).length
  have hk : Counts s k := hw.length.add (Counts.constant _ 1)
  have hm := hw.length.eval (cap Ck)
  have hT := hw.length.eval Ck.time
  have hl := (hm.add (Counts.constant _ 1)).mul (hm.eval P.advice)
  obtain ⟨hr, hp⟩ := fgm_counts (hw.length.eval Ck.coins)
    (hT.add (hT.mul (hm.eval P.proofSize)))
  obtain ⟨ha, hs⟩ := Writes.blocks (n := fun x => k x * tapeSize Ck (w x).length) hl ht
  have col := Counts.column s k
  have r := Writes.subrow (m := fun z : Rows k => k z.1) (hr.row k) (hs.row k) (fun z => z.2) col
  have z := Writes.subrow (m := fun z : Rows k => k z.1) (hp.row k) (hy.row k) (fun z => z.2) col
  exact Tests.allBits hk _ (amplified_writer Ck P (hm.row k) true (hw.row k) (hb.row k) _ (ha.row k) _ r _ z)

theorem repeated_complete
    (ht : ∀ m a (q : List Bool), q.length ≤ m → ∃ bit e, P.check m a q bit e = true)
    (w : List Bool) (t : Transcript (rowSize Ck P w.length)) :
    ∃ y, repeated Ck P w (characteristic O w) t y = true := by
  let sp := readPair (m := P.length ((cap Ck).eval w.length))
    (n := copies w.length * tapeSize Ck w.length) t
  choose z hz using fun i : Fin (copies w.length) =>
    total_complete Ck P (w := w) le_rfl (ht _ sp.1) (readTable sp.2 i)
  obtain ⟨y, hy⟩ := table_onto_bits (copies w.length) (proofSize Ck P w.length) z
  refine ⟨y, List.all_eq_true.mpr ?_⟩
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact (congrArg (amplified Ck P true w (characteristic O w) sp.1 (readTable sp.2 i))
    (congrFun hy i)).trans (hz i)

private def badAt (n : Nat) (a : P.RowsAt ((cap Ck).eval n)) (w : List Bool)
    (e : w.length = n) (s : Transcript (tapeSize Ck n)) : Prop :=
  ∃ y, amplified Ck P true w (!characteristic O w) (e.symm ▸ a) (e.symm ▸ s) y = true

private theorem badAt_bound (n : Nat) (a : P.RowsAt ((cap Ck).eval n))
    (ha : P.Exact O _ a) (w : List Bool) (e : w.length = n) :
    2 * eventCount _ (badAt Ck P n a w e) ≤ Fintype.card (Transcript (tapeSize Ck n)) := by
  subst n
  exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans
    (exact_sound Ck P (w := w) (b := !characteristic O w) ha (by simp))

theorem repeated_sound (ok : P.Correct O) (n : Nat) :
    ∃ t : Transcript (rowSize Ck P n), ∀ (w : List Bool) (e : w.length = n) b y,
      repeated Ck P w b (e.symm ▸ t) y = true → b = characteristic O w := by
  obtain ⟨a, ha⟩ := AdviceTable.exists_exact ok ((cap Ck).eval n)
  let bad (x : Transcript n) := badAt Ck P n a (List.ofFn x) List.length_ofFn
  have hsz : Fintype.card (Transcript n) < 2 ^ copies n := by
    simp only [Transcript, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  obtain ⟨ts, hts⟩ := fixed_tapes_avoid (copies n) hsz bad
    (fun x => badAt_bound Ck P n a ha (List.ofFn x) List.length_ofFn)
  obtain ⟨r, hr⟩ := table_onto_bits (copies n) (tapeSize Ck n) ts
  obtain ⟨t, ht⟩ := pair_onto_bits _ _ (a, r)
  refine ⟨t, fun w e b y hy => ?_⟩
  subst n
  by_contra hne
  have eb : b = !characteristic O w := by
    revert hne; cases b <;> cases characteristic O w <;> decide
  subst b
  obtain ⟨i, hi⟩ := hts w.get
  apply hi
  have hcast : ∀ (u : List Bool) (e : u.length = w.length), u = w →
      badAt Ck P w.length a u e (ts i) = badAt Ck P w.length a w rfl (ts i) := by
    rintro _ _ rfl; rfl
  unfold bad
  rw [hcast _ _ (List.ofFn_get w)]
  refine ⟨readTable y i, ?_⟩
  have h := (List.all_eq_true.mp hy) _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have ee : amplified Ck P true w (!characteristic O w) a
      (readTable r i) (readTable y i) = true := by
    simpa only [ht, id_eq] using h
  exact (congrArg (fun z => amplified Ck P true w (!characteristic O w) a z (readTable y i))
    (congrFun hr i).symm).trans ee

include Ck in
theorem covering (ok : P.Correct O)
    (ht : ∀ m a (q : List Bool), q.length ≤ m → ∃ bit e, P.check m a q bit e = true) :
    ∃ R : AdviceTable, R.Correct O ∧ ShiftBatch.Covering R O := by
  have hn := (Writes.input (id : List Bool → List Bool)).length
  have hm := hn.eval (cap Ck)
  have hT := hn.eval Ck.time
  have hl := (hm.add (Counts.constant _ 1)).mul (hm.eval P.advice)
  obtain ⟨hr, hp⟩ := fgm_counts (hn.eval Ck.coins) (hT.add (hT.mul (hm.eval P.proofSize)))
  have hk := hn.add (Counts.constant _ 1)
  exact ShiftBatch.covering_of_tests (d := rowSize Ck P)
    (k := fun n => copies n * proofSize Ck P n)
    (hl.add (hk.mul hr)) (hk.mul hp) (repeated Ck P)
    (repeated_writer Ck P) (repeated_complete Ck P ht) (repeated_sound Ck P ok)

end
end CertifiedCheck

/-- Checkability suffices in the total multivalued case. This does not
require a decreasing self-reduction or uniqueness on invalid advice. -/
theorem checkable_npmvt_low {O : List Bool → Prop}
    (hchk : UniformCheckable O) (ht : InNPMVtPoly O) : LowForSigmaTwo O := by
  obtain ⟨Ck⟩ := CertifiedCheck.checker_exists hchk
  obtain ⟨P, ok, total⟩ := ht
  obtain ⟨R, correct, cover⟩ := CertifiedCheck.covering Ck P ok total
  exact covering_low_sigma_two correct cover

end NPOracle.H2Lowness
