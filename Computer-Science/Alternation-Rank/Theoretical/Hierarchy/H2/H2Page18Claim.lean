import Theoretical.Hierarchy.H2.H2CertifiedCheck

namespace NPOracle.H2Lowness.Page18

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed RawParityWitnessVerifierTM BinaryResidue
open AdaptiveSATBlocks (readPair readTable)

noncomputable section

variable (P : AdviceTable) (B C : Generator) (p c : Polynomial Nat)
  {O : List Bool → Prop}

private def run (n : Nat) (w : List Bool) (b : Bool) (a : P.RowsAt n)
    (r : Transcript (c.eval n)) (z : Transcript (p.eval n)) : Bool :=
  let x := frame w (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))
  if b then decide (B.generate x = [true]) else decide (C.generate x = [true])

/-- Only the equal-length instances of the claim are needed. -/
private def works (O : List Bool → Prop) :=
  ∀ n (w : List Bool), w.length = n → ∀ a : P.RowsAt n, SafeAdvice P n a →
    (∀ r, ∃ z, run P B C p c n w (characteristic O w) a r z = true) ∧
    4 * eventCount _ (fun r => ∃ z, run P B C p c n w (!characteristic O w) a r z = true)
      ≤ Fintype.card (Transcript (c.eval n))

private theorem unpack (claim : AK02Page18Claim P O) :
    ∃ B C p c, works P B C p c O := by
  obtain ⟨U, V, q, d, h⟩ := claim
  refine ⟨U, V, q, d, fun n w e a ha => ?_⟩
  obtain ⟨yes,no⟩ := h n w e.le a ha
  by_cases hw : O w
  · simpa [run, characteristic, hw] using yes hw
  · simpa [run, characteristic, hw] using no hw

private def pub (n : Nat) := P.length n + (n+1) * c.eval n
private def cert (n : Nat) := UniformCheck.refuterBits P n + (n+1) * p.eval n

/-- A pair of conflicting certificates excuses the row. On a safe
row the prover has to pass each public challenge with that very row. -/
private def test (w : List Bool) (b : Bool) (t : Transcript (pub P c w.length))
    (y : Transcript (cert P p w.length)) :=
  let n := w.length
  let u := readPair (m := P.length n) (n := (n+1) * c.eval n) t
  let v := readPair (m := UniformCheck.refuterBits P n) (n := (n+1) * p.eval n) y
  !(UniformCheck.noConflict P n u.1 v.1) ||
    (List.ofFn fun i : Fin (n+1) => run P B C p c n w b u.1
      (readTable u.2 i) (readTable v.2 i)).all id

private theorem complete (h : works P B C p c O) (w : List Bool) (t : Transcript (pub P c w.length)) :
    ∃ y, test P B C p c w (characteristic O w) t y = true := by
  let n := w.length
  let u := readPair (m := P.length n) (n := (n+1) * c.eval n) t
  by_cases safe : SafeAdvice P n u.1
  · have step := (h _ w rfl _ safe).1
    obtain ⟨z, good⟩ := (exists_table_iff fun (i : Fin (n+1)) y =>
      run P B C p c n w (characteristic O w) u.1 (readTable u.2 i) y).mpr (fun i => step _)
    obtain ⟨y, hy⟩ := pair_onto_bits (UniformCheck.refuterBits P n) ((n+1) * p.eval n)
      (fun _ => false, z)
    refine ⟨y, ?_⟩
    unfold test
    dsimp only
    rw [hy, Bool.or_eq_true]
    exact .inr good
  · have fail := mt (UniformCheck.noConflict_iff P n u.1).mp safe
    obtain ⟨v, bad⟩ := not_forall.mp fail
    obtain ⟨y, hy⟩ := pair_onto_bits (UniformCheck.refuterBits P n) ((n+1) * p.eval n)
      (v, fun _ => false)
    refine ⟨y, ?_⟩
    unfold test
    dsimp only
    rw [hy, Bool.or_eq_true, Bool.not_eq_true']
    exact .inl (Bool.eq_false_iff.mpr bad)

private theorem sound (ok : P.Correct O) (h : works P B C p c O) (n : Nat) :
    ∃ t : Transcript (pub P c n), ∀ (w : List Bool) (e : w.length = n) b y,
      test P B C p c w b (e.symm ▸ t) y = true → b = characteristic O w := by
  obtain ⟨a, ha⟩ := AdviceTable.exists_exact ok n
  let bad (x : Transcript n) (r : Transcript (c.eval n)) :=
    ∃ z, run P B C p c n (List.ofFn x) (!characteristic O (List.ofFn x)) a r z = true
  have small (x : Transcript n) : 2 * eventCount _ (bad x) ≤ Fintype.card (Transcript (c.eval n)) :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans
      (h n _ List.length_ofFn a ha.strong).2
  have card : Fintype.card (Transcript n) < 2 ^ (n+1) := by
    simp only [Transcript, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
  obtain ⟨rs, avoid⟩ := OracleDecision.fixed_tapes_avoid (n+1) card bad small
  obtain ⟨r, hr⟩ := table_onto_bits (n+1) (c.eval n) rs
  obtain ⟨t, ht⟩ := pair_onto_bits _ _ (a, r)
  refine ⟨t, fun w e b y pass => ?_⟩
  subst n
  by_contra wrong
  have eb : b = !characteristic O w := by
    revert wrong; cases b <;> cases characteristic O w <;> decide
  subst b
  obtain ⟨i, hi⟩ := avoid w.get
  apply hi
  unfold bad
  rw [List.ofFn_get]
  simp only [test, ht, (UniformCheck.noConflict_iff P _ a).mpr ha.strong, Bool.not_true,
    Bool.false_or, hr] at pass
  exact ⟨_, List.all_eq_true.mp pass _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

private theorem clock {X : Type} {s : X → List Bool} (w : X → List Bool) (b : X → Bool)
    (t : ∀ x, Transcript (pub P c (w x).length)) (y : ∀ x, Transcript (cert P p (w x).length))
    (hw : Writes s w) (hb : Tests s b)
    (ht : Writes s (fun x => List.ofFn (t x))) (hy : Writes s (fun x => List.ofFn (y x))) :
    Tests s (fun x => test P B C p c (w x) (b x) (t x) (y x)) := by
  let k := fun x => (w x).length + 1
  have hn := hw.length
  have hk := hn.add (Counts.constant _ 1)
  have hc := hn.eval c
  have hp := hn.eval p
  have he := hn.eval P.proofSize
  obtain ⟨ha, hs⟩ := Writes.blocks (n := fun x => k x * c.eval (w x).length)
    (hk.mul (hn.eval P.advice)) ht
  obtain ⟨hv, hz⟩ := Writes.blocks (n := fun x => k x * p.eval (w x).length)
    (hk.add (he.add he)) hy
  have safe := UniformCheck.challenge_writer P hn _ ha _ hv
  have col := Counts.column s k
  have r := Writes.subrow (m := fun z : Rows k => k z.1) (hc.row k) (hs.row k) (fun z => z.2) col
  have z := Writes.subrow (m := fun z : Rows k => k z.1) (hp.row k) (hz.row k) (fun z => z.2) col
  have src := (hw.row k).pair ((ha.row k).pair (z.pair r))
  have yes := (src.map (g := B.generate) ⟨B, rfl⟩).equalWord (Writes.fixed _ [true])
  have no := (src.map (g := C.generate) ⟨C, rfl⟩).equalWord (Writes.fixed _ [true])
  apply safe.not.or
  apply Tests.allBits hk
  refine (Writes.branch (hb.row k) yes no).eq ?_
  intro x
  cases e : b x.1 <;> simp only [run, e, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- The intended page 18 claim supplies a table that covers the
true answer on every row. The conflict branch cannot fire on the
exact row used in the soundness proof. No checker is needed here. -/
theorem claim_covering (ok : P.Correct O) (claim : AK02Page18Claim P O) :
    ∃ R : AdviceTable, R.Correct O ∧ ShiftBatch.Covering R O := by
  obtain ⟨U,V,q,d,h⟩ := unpack P claim
  have hn := (Writes.input (id : List Bool → List Bool)).length
  have hk := hn.add (Counts.constant _ 1)
  have hp := hn.eval P.proofSize
  exact ShiftBatch.covering_of_tests (d := pub P d) (k := cert P q)
    ((hk.mul (hn.eval P.advice)).add (hk.mul (hn.eval d)))
    ((hk.add (hp.add hp)).add (hk.mul (hn.eval q)))
    (test P U V q d) (clock P U V q d) (complete P U V q d h) (sound P U V q d ok h)

theorem claim_low (ok : P.Correct O) (claim : AK02Page18Claim P O) :
    LowForSigmaTwo O := by
  obtain ⟨R, exactR, cover⟩ := claim_covering P ok claim
  exact covering_low_sigma_two exactR cover

private theorem readback (b : Bool) :
    ∃ V : Generator, ∀ (n : Nat) (w : List Bool) (a : P.RowsAt n) (z : P.ProofAt n) (r : Transcript n),
      V.generate (frame w (frame (List.ofFn a) (frame (List.ofFn z) (List.ofFn r)))) =
        [P.check n a w b z] := by
  let D := Σ n : Nat, List Bool × P.RowsAt n × P.ProofAt n × Transcript n
  let src (x : D) := frame x.2.1 (frame (List.ofFn x.2.2.1)
    (frame (List.ofFn x.2.2.2.1) (List.ofFn x.2.2.2.2)))
  obtain ⟨hw,h⟩ := read_frame (w := fun x : D => x.2.1)
    (r := fun x => frame (List.ofFn x.2.2.1) (frame (List.ofFn x.2.2.2.1)
      (List.ofFn x.2.2.2.2))) (Writes.input src)
  obtain ⟨ha,h'⟩ := read_frame (w := fun x : D => List.ofFn x.2.2.1)
    (r := fun x => frame (List.ofFn x.2.2.2.1) (List.ofFn x.2.2.2.2)) h
  obtain ⟨hz,hr⟩ := read_frame (w := fun x : D => List.ofFn x.2.2.2.1)
    (r := fun x => List.ofFn x.2.2.2.2) h'
  have hn : Counts src Sigma.fst := hr.length.same fun _ => List.length_ofFn
  obtain ⟨V,hV⟩ := P.check_writer hn _ ha hw (Tests.fixed _ b) _ hz
  exact ⟨V,fun n w a z r => hV ⟨n,w,a,z,r⟩⟩

theorem exact_of_safe (all : ShiftBatch.Covering P O) {m : Nat} {a : P.RowsAt m}
    (safe : SafeAdvice P m a) : P.Exact O m a := by
  intro w fit b
  obtain ⟨z,hz⟩ := all _ a _ fit
  refine ⟨fun ⟨y,hy⟩ => ?_, fun e => e.symm ▸ ⟨z,hz⟩⟩
  exact (OracleDecision.completed_answer_agrees _ safe hy).symm.trans
    (OracleDecision.completed_answer_agrees _ safe hz)

/-- With coverage, every safe row is exact. The verifier reads the
bound from the length of the public string and ignores its bits. -/
theorem claim_of_covering (all : ShiftBatch.Covering P O) : AK02Page18Claim P O := by
  obtain ⟨U,hu⟩ := readback P true
  obtain ⟨V,hv⟩ := readback P false
  refine ⟨U,V,P.proofSize,X,fun m w fit a safe => ?_⟩
  have exactA := exact_of_safe P all safe w fit
  simp only [eval_X, hu, hv, List.cons.injEq, and_true, exactA]
  by_cases hw : O w <;> simp [characteristic, hw, eventCount]

/-- For a checkable language, choosing the representation of advice
freely makes the intended claim equivalent to a total multivalued
verifier. This equivalence does not totalize an arbitrary verifier. -/
theorem claim_iff_total (check : UniformCheckable O) :
    (∃ P : AdviceTable, P.Correct O ∧ AK02Page18Claim P O) ↔ InNPMVtPoly O := by
  constructor
  · rintro ⟨Q,hQ,h⟩
    obtain ⟨R,ok,cover⟩ := claim_covering Q hQ h
    exact ⟨R,ok,fun n a w fit => ⟨_,cover n a w fit⟩⟩
  · rintro ⟨Q,ok,ht⟩
    obtain ⟨K⟩ := CertifiedCheck.checker_exists check
    obtain ⟨R,hR,cover⟩ := CertifiedCheck.covering K Q ok ht
    exact ⟨R,hR,claim_of_covering R cover⟩

end
end NPOracle.H2Lowness.Page18
