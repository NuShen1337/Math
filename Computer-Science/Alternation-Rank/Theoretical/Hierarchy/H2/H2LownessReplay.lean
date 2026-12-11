import Theoretical.Hierarchy.H2.H2LownessModel
import Theoretical.Machines.BitOracle.BitOracleReplay
import Theoretical.Machines.BitOracle.BitOracleTrace
import Theoretical.Machines.Core.HistoryFlag
import Theoretical.Hierarchy.Advice.AdviceTable
import Theoretical.Hierarchy.Advice.UniformTwoPadded
import Theoretical.Hierarchy.Advice.PublicProofTable
import Theoretical.Hierarchy.Advice.PublicProof
import Theoretical.Hierarchy.Advice.ShiftBatch
import Theoretical.Hierarchy.Advice.OracleAmplification
import Theoretical.Hierarchy.Advice.FixedCheckerTapes
import Theoretical.Hierarchy.Advice.UniformSATBatch
import Theoretical.Hierarchy.Advice.UniformParityCheck
import Theoretical.Hierarchy.Advice.UniformParityTimedCheck
import Theoretical.Hierarchy.Advice.UniformParityCertificate
import Theoretical.Machines.BitOracle.BitOracleObserve
import Theoretical.Machines.BitOracle.BitOracleRepeatStep

open scoped BigOperators

namespace NPOracle.H2Lowness

open Polynomial BitOracleTime BitOracleReplay BitEmit
  SATQueryCertificate RawSATBatch OracleDecision
  TodaExistential.Timed BitOracleCount BinaryResidue
  RawParityWitnessVerifierTM
open BitQuerySubstitution (Returns TracedReturns)
open AdaptiveSATBlocks (readPair readTable Tape coinCode)

section ReplayHelpers

theorem returns_unique {M : Machine} {A : List Bool → Bool} {u o₁ o₂ : List Bool} {t₁ t₂ : Nat}
    (h₁ : Returns M A u o₁ t₁) (h₂ : Returns M A u o₂ t₂) : o₁ = o₂ := by
  obtain ⟨c₁, r₁, s₁, e₁⟩ := h₁
  obtain ⟨c₂, r₂, s₂, e₂⟩ := h₂
  obtain ⟨q₁, _, _, tr₁⟩ := TraceWithin.of_run M.queryAt r₁
  obtain ⟨q₂, _, _, tr₂⟩ := TraceWithin.of_run M.queryAt r₂
  have stop₁ : M.step A c₁ = none := by cases c₁ with | mk l _ _ => simp only at s₁; subst s₁; rfl
  have stop₂ : M.step A c₂ = none := by cases c₂ with | mk l _ _ => simp only at s₂; subst s₂; rfl
  obtain ⟨hc, _, _⟩ := tr₁.unique_at_halt stop₁ tr₂ stop₂
  rw [← e₁, hc, e₂]

theorem returns_of_traced {M : Machine} {A : List Bool → Bool} {u out : List Bool} {t : Nat}
    {qs : List (List Bool)} (h : TracedReturns M A u out t qs) : Returns M A u out t := by
  obtain ⟨c, tr, s, e⟩ := h
  exact ⟨c, tr.to_run, s, e⟩

theorem returns_of_trace {M : Machine} {A : List Bool → Bool} {u : List Bool} {d : M.base.Cfg}
    {k T : Nat} {qs : List (List Bool)}
    (tr : Trace (M.step A) M.queryAt (initial M u) d k qs) (hk : k ≤ T) (s : d.l = none) :
    Returns M A u ((d.stk M.base.k₁).map M.outputAlphabet) T :=
  ⟨d, (show TraceWithin _ _ _ _ T qs from ⟨k, hk, tr⟩).to_run, s, rfl⟩

theorem query_len_le_of_trace {M : Machine} {A : List Bool → Bool} {u : List Bool} {d : M.base.Cfg}
    {k : Nat} {qs : List (List Bool)}
    (tr : Trace (M.step A) M.queryAt (initial M u) d k qs) {q : List Bool} (hq : q ∈ qs) :
    q.length ≤ u.length + k * BitOracleRepeat.growth M := by
  have haux : ∀ {c e : M.base.Cfg} {n : Nat} {log : List (List Bool)},
      Trace (M.step A) M.queryAt c e n log → q ∈ log →
      q.length ≤ (c.stk M.queryStack).length + n * BitOracleRepeat.growth M := by
    intro c e n log htr
    induction htr with
    | refl => intro hm; cases hm
    | @next a b _ m rest step _ ih =>
      intro hm
      simp only [List.mem_append] at hm
      rcases hm with hq' | hm
      · obtain ⟨l, v, stk⟩ := a
        cases l with
        | none => cases hq'
        | some l =>
          simp only [Machine.queryAt, Option.bind_some] at hq'
          split at hq'
          · simp only [Option.toList_some, List.mem_singleton] at hq'
            rw [hq', List.length_map]
            exact Nat.le_add_right _ _
          · cases hq'
      · have h1 := BitOracleRepeat.work_size M A (n := 1) ⟨⟨⟨1, step⟩, le_rfl⟩⟩ M.queryStack
        rw [one_mul] at h1
        have h2 := ih hm
        rw [Nat.succ_mul]
        omega
  refine (haux tr hq).trans (Nat.add_le_add_right ?_ _)
  by_cases e : M.queryStack = M.base.k₀
  · rw [initial, e, BitMachineCompose.init_at, List.length_map]
  · rw [initial, BitMachineCompose.init_else _ _ e]; exact Nat.zero_le _

theorem pair_onto_bits (m n : Nat) : Function.Surjective (@readPair m n) :=
  PaddedBatch.Decode.pair_onto (PaddedBatch.Decode.bits_onto m) (PaddedBatch.Decode.bits_onto n)

theorem table_onto_bits (m n : Nat) : Function.Surjective (@readTable m n) :=
  PaddedBatch.Decode.rows_onto m (PaddedBatch.Decode.bits_onto n)

theorem exists_table_iff {r k : Nat} (test : Fin r → Transcript k → Bool) :
    (∃ p : Transcript (r * k), (List.ofFn fun i => test i (readTable p i)).all id = true) ↔
      ∀ i, ∃ y, test i y = true := by
  constructor
  · rintro ⟨p, hp⟩ i
    simp only [List.all_eq_true, List.mem_ofFn] at hp
    exact ⟨readTable p i, hp _ ⟨i, rfl⟩⟩
  · intro h
    choose f hf using h
    obtain ⟨p, hp⟩ := table_onto_bits r k f
    refine ⟨p, ?_⟩
    simp only [hp, List.all_eq_true, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact hf i

theorem take_ofFn_succ {T : Nat} (ans : Transcript T) {j : Nat} (hj : j < T) :
    (List.ofFn ans).take (j + 1) = (List.ofFn ans).take j ++ [ans ⟨j, hj⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.getElem_ofFn]

private theorem advance_of_step {M : Machine} {A : List Bool → Bool} {a b : M.base.Cfg}
    (step : M.step A a = some b) (bit : Bool)
    (hbit : (M.queryAt a).isSome = true → bit = A (query M a)) :
    advance M a bit = b := by
  obtain ⟨l, v, stk⟩ := a
  cases l with
  | none => cases step
  | some l =>
    cases e : M.calls l with
    | false =>
      simp only [Machine.step, e, Bool.false_eq_true, ↓reduceIte] at step
      simp only [advance, instruction, e, Bool.false_eq_true, ↓reduceIte]
      exact Option.some.inj step
    | true =>
      have hb : bit = A (query M ⟨some l, v, stk⟩) := hbit (by simp [Machine.queryAt, e])
      simp only [Machine.step, e, ↓reduceIte] at step
      simp only [advance, instruction, e, ↓reduceIte, hb, query]
      exact Option.some.inj step

private theorem replay_halted {M : Machine} {c : M.base.Cfg} (h : c.l = none) (bs : List Bool) :
    bs.foldl (advance M) c = c := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, advance, h]
    exact ih

theorem traceCertified_iff {M : Machine} {P : AdviceTable} {m : Nat} {a : P.RowsAt m}
    {T : Nat} {input : List Bool} {ans : Transcript T}
    {proofs : Transcript (T * P.proofSize.eval m)} :
    traceCertified M P m a T input ans proofs = true ↔
      ∀ j : Fin T,
        let cfg := replay M input ((List.ofFn ans).take j.val)
        (M.queryAt cfg).isSome = true →
          P.check m a (query M cfg) (ans j) (readTable proofs j) = true := by
  simp only [traceCertified, List.all_eq_true, List.mem_ofFn, id_eq]
  constructor
  · intro h j hj
    have h1 := h _ ⟨j, rfl⟩
    simpa only [hj, Bool.not_true, Bool.false_or] using h1
  · rintro h _ ⟨j, rfl⟩
    cases e : (M.queryAt (replay M input ((List.ofFn ans).take j.val))).isSome
    · simp
    · simpa using h j e

theorem traceCertified_agrees {M : Machine} {A : List Bool → Bool} {P : AdviceTable} {m : Nat}
    {a : P.RowsAt m} {T k : Nat} {input : List Bool} {d : M.base.Cfg} {qs : List (List Bool)}
    {ans : Transcript T} {proofs : Transcript (T * P.proofSize.eval m)}
    (tr : Trace (M.step A) M.queryAt (initial M input) d k qs) (hk : k ≤ T) (stop : d.l = none)
    (sound : ∀ q b y, P.check m a q b y = true → b = A q)
    (cert : traceCertified M P m a T input ans proofs = true) :
    replay M input (List.ofFn ans) = d := by
  have hcert := traceCertified_iff.mp cert
  have haux : ∀ {c e : M.base.Cfg} {n : Nat} {log : List (List Bool)},
      Trace (M.step A) M.queryAt c e n log →
      ∀ {i : Nat}, i + n = k → replay M input ((List.ofFn ans).take i) = c →
      replay M input ((List.ofFn ans).take k) = e := by
    intro c e n log htr
    induction htr with
    | refl =>
      intro i hi hcur
      have hik : i = k := by omega
      rwa [← hik]
    | @next u v _ r rest step _ ih =>
      intro i hi hcur
      have hj : i < T := by omega
      have hstep := advance_of_step step (ans ⟨i, hj⟩) (fun hq => by
        have hc := hcert ⟨i, hj⟩ (hcur.symm ▸ hq)
        rw [hcur] at hc
        exact sound _ _ _ hc)
      exact ih (i := i + 1) (by omega) (by rw [take_ofFn_succ ans hj, Batch.replay_snoc, hcur, hstep])
  have h := haux tr (Nat.zero_add k) rfl
  rw [← List.take_append_drop k (List.ofFn ans), replay, List.foldl_append]
  change ((List.ofFn ans).drop k).foldl (advance M) (replay M input ((List.ofFn ans).take k)) = d
  rw [h]
  exact replay_halted stop _

theorem traceCertified_report {M : Machine} {A : List Bool → Bool} {P : AdviceTable} {m : Nat}
    {a : P.RowsAt m} {T : Nat} {input : List Bool} {b : Bool}
    {ans : Transcript T} {proofs : Transcript (T * P.proofSize.eval m)}
    (ran : Returns M A input [b] T)
    (sound : ∀ q bit y, P.check m a q bit y = true → bit = A q)
    (cert : traceCertified M P m a T input ans proofs = true) :
    report M (replay M input (List.ofFn ans)) = b := by
  obtain ⟨d, r, stop, out⟩ := ran
  obtain ⟨qs, k, hk, tr⟩ := TraceWithin.of_run M.queryAt r
  rw [traceCertified_agrees tr hk stop sound cert, report, out]
  rfl

private def traceAnswers (M : Machine) (A : List Bool → Bool) (input : List Bool) :
    (T : Nat) → List Bool
  | 0 => []
  | T + 1 =>
    let pref := traceAnswers M A input T
    pref ++ [A (query M (replay M input pref))]

private theorem traceAnswers_length (M : Machine) (A : List Bool → Bool) (input : List Bool)
    (T : Nat) : (traceAnswers M A input T).length = T := by
  induction T with
  | zero => rfl
  | succ T ih => simp [traceAnswers, ih]

private theorem traceAnswers_take (M : Machine) (A : List Bool → Bool) (input : List Bool)
    {j T : Nat} (h : j ≤ T) :
    (traceAnswers M A input T).take j = traceAnswers M A input j := by
  induction T with
  | zero =>
    cases j with
    | zero => rfl
    | succ _ => omega
  | succ T ih =>
    by_cases hj : j = T + 1
    · subst hj; exact List.take_of_length_le (by rw [traceAnswers_length])
    · rw [traceAnswers, List.take_append_of_le_length (by rw [traceAnswers_length]; omega)]
      exact ih (by omega)

private theorem traceAnswers_get {M : Machine} {A : List Bool → Bool} {input : List Bool}
    {T j : Nat} (hj : j < T) :
    (traceAnswers M A input T)[j]'(by rw [traceAnswers_length]; exact hj) =
      A (query M (replay M input (traceAnswers M A input j))) := by
  induction T with
  | zero => omega
  | succ T ih =>
    by_cases h : j < T
    · simp only [traceAnswers]
      rw [List.getElem_append_left (by rw [traceAnswers_length]; exact h)]
      exact ih h
    · have heq : j = T := by omega
      subst heq
      simp only [traceAnswers]
      rw [List.getElem_append_right (by rw [traceAnswers_length])]
      simp [traceAnswers_length]

theorem traceCertified_honest {M : Machine} {A : List Bool → Bool} {P : AdviceTable} {m : Nat}
    {a : P.RowsAt m} {T k : Nat} {input : List Bool} {d : M.base.Cfg} {qs : List (List Bool)}
    (tr : Trace (M.step A) M.queryAt (initial M input) d k qs) (hk : k ≤ T) (stop : d.l = none)
    (cov : ∀ q ∈ qs, ∃ y, P.check m a q (A q) y = true) :
    ∃ (ans : Transcript T) (proofs : Transcript (T * P.proofSize.eval m)),
      traceCertified M P m a T input ans proofs = true ∧
      replay M input (List.ofFn ans) = d := by
  let ans : Transcript T := fun j =>
    (traceAnswers M A input T)[j.val]'(by rw [traceAnswers_length]; exact j.isLt)
  have hofFn : List.ofFn ans = traceAnswers M A input T := by
    apply List.ext_getElem
    · simp [traceAnswers_length]
    · intro i hi _; simp [ans]
  have hstep_all : ∀ {c e : M.base.Cfg} {n : Nat} {log : List (List Bool)},
      Trace (M.step A) M.queryAt c e n log →
      ∀ {i : Nat}, i + n = k → replay M input (traceAnswers M A input i) = c →
      replay M input (traceAnswers M A input k) = e ∧
      ∀ j : Nat, i ≤ j → j < k →
        let cfg := replay M input (traceAnswers M A input j)
        (M.queryAt cfg).isSome = true → query M cfg ∈ log := by
    intro c e n log htr
    induction htr with
    | refl =>
      intro i hi hcur
      refine ⟨by have hik : i = k := by omega
                 rw [← hik]; exact hcur, fun j h1 h2 => by omega⟩
    | @next u v _ r rest step _ ih =>
      intro i hi hcur
      have hnext : replay M input (traceAnswers M A input (i + 1)) = v := by
        rw [traceAnswers, Batch.replay_snoc, hcur]
        exact advance_of_step step _ (fun _ => rfl)
      obtain ⟨hend, hmem⟩ := ih (by omega) hnext
      refine ⟨hend, fun j h1 h2 hq => ?_⟩
      simp only [List.mem_append]
      by_cases hij : j = i
      · subst hij
        left
        rw [hcur] at hq ⊢
        obtain ⟨l, reg, stk⟩ := u
        cases l with
        | none => cases hq
        | some l =>
          simp only [Machine.queryAt, Option.bind_some] at hq ⊢
          split at hq
          · rename_i hcl; simp [hcl, query]
          · cases hq
      · exact Or.inr (hmem j (by omega) h2 hq)
  obtain ⟨hend, hmem⟩ := hstep_all tr (Nat.zero_add k) rfl
  have hfinal : ∀ j, k ≤ j → replay M input (traceAnswers M A input j) = d := by
    intro j hj
    induction j with
    | zero =>
      cases k with
      | zero => exact hend
      | succ _ => omega
    | succ j ih =>
      by_cases hjk : k ≤ j
      · rw [traceAnswers, Batch.replay_snoc, ih hjk]; simp [advance, stop]
      · have heq : j + 1 = k := by omega
        rwa [heq]
  have hex : ∀ j : Fin T, ∃ y : P.ProofAt m,
      let cfg := replay M input ((List.ofFn ans).take j.val)
      (M.queryAt cfg).isSome = true → P.check m a (query M cfg) (ans j) y = true := by
    intro j
    rw [hofFn, traceAnswers_take M A input (Nat.le_of_lt j.isLt)]
    by_cases hjk : j.val < k
    · by_cases hq : (M.queryAt (replay M input (traceAnswers M A input j.val))).isSome = true
      · obtain ⟨y, hy⟩ := cov _ (hmem j.val (Nat.zero_le _) hjk hq)
        refine ⟨y, fun _ => ?_⟩
        have ha : ans j = A (query M (replay M input (traceAnswers M A input j.val))) :=
          traceAnswers_get j.isLt
        rwa [ha]
      · exact ⟨fun _ => false, fun h => (hq h).elim⟩
    · refine ⟨fun _ => false, fun hq => ?_⟩
      rw [hfinal j.val (by omega)] at hq
      cases d with | mk l _ _ => simp only at stop; subst stop; cases hq
  choose f hf using hex
  obtain ⟨proofs, hproofs⟩ := table_onto_bits T (P.proofSize.eval m) f
  refine ⟨ans, proofs, traceCertified_iff.mpr fun j hj => ?_, ?_⟩
  · rw [hproofs]; exact hf j hj
  · rw [hofFn]; exact hfinal T hk

theorem traceCertified_writer (M : Machine) (P : AdviceTable) {X : Type} {s : X → List Bool}
    {m T : X → Nat} {input : X → List Bool} (hm : Counts s m)
    (a : ∀ x, P.RowsAt (m x)) (ha : Writes s (fun x => List.ofFn (a x)))
    (hT : Counts s T) (hin : Writes s input)
    (ans : ∀ x, Transcript (T x)) (hans : Writes s (fun x => List.ofFn (ans x)))
    (proofs : ∀ x, Transcript (T x * P.proofSize.eval (m x)))
    (hpr : Writes s (fun x => List.ofFn (proofs x))) :
    Tests s (fun x => traceCertified M P (m x) (a x) (T x) (input x) (ans x) (proofs x)) := by
  have col := Counts.column s T
  have pref : Writes (rowInput s T) (fun z => (List.ofFn (ans z.1)).take z.2.val) :=
    (hans.row T).take col
  have flag := Batch.history_flag M (hin.row T) pref
  have qword : Writes (rowInput s T)
      (fun z => query M (replay M (input z.1) ((List.ofFn (ans z.1)).take z.2.val))) :=
    (Batch.result_writer M (hin.row T) pref false).eq fun _ => rfl
  have bit := Tests.digit (f := fun z : Rows T => ans z.1) (hans.row T) (fun z => z.2) col
  have prf := Writes.subrow (m := fun z : Rows T => T z.1) ((hm.eval P.proofSize).row T)
    (bits := fun z => proofs z.1) (hpr.row T) (fun z => z.2) col
  have chk := P.check_writer (hm.row T) (fun z => a z.1) (ha.row T) qword bit _ prf
  exact Tests.allBits hT
    (fun x j => !(M.queryAt (replay M (input x) ((List.ofFn (ans x)).take j.val))).isSome ||
      P.check (m x) (a x) (query M (replay M (input x) ((List.ofFn (ans x)).take j.val)))
        (ans x j) (readTable (proofs x) j))
    (flag.not.or chk)

/-- Any language with an `AdviceTable` that is both `Correct` (has an exact row)
and `Covering` (every row proves the true bit) is low for `Σ₂^p`. -/
theorem covering_low_sigma_two {O : List Bool → Prop} {P : AdviceTable}
    (ok : P.Correct O) (all : ShiftBatch.Covering P O) : LowForSigmaTwo O := by
  intro L ⟨M, p, q, time, hL⟩
  let uLen : Polynomial Nat := 2 * X + 1 + p
  let inLen : Polynomial Nat := 2 * uLen + 1 + q
  let cap : Polynomial Nat := inLen + time * C (BitOracleRepeat.growth M)
  let first (n : Nat) := p.eval n + P.length (cap.eval n)
  let second (n : Nat) := q.eval n + (time.eval n + time.eval n * P.proofSize.eval (cap.eval n))
  let test (w : List Bool) (u : Transcript (first w.length)) (v : Transcript (second w.length)) : Bool :=
    let n := w.length
    let m := cap.eval n
    let T := time.eval n
    let left := readPair (m := p.eval n) (n := P.length m) u
    let right := readPair (m := q.eval n) (n := T + T * P.proofSize.eval m) v
    let tail := readPair (m := T) (n := T * P.proofSize.eval m) right.2
    let inp := beforeInput (beforeInput w left.1) right.1
    !(traceCertified M P m left.2 T inp tail.1 tail.2) ||
      report M (replay M inp (List.ofFn tail.1))
  have idn := (Writes.input (id : List Bool → List Bool)).length
  have hm0 := idn.eval cap
  have hfirst : Counts (id : List Bool → List Bool) (fun w => first w.length) :=
    (idn.eval p).add ((hm0.add (Counts.constant _ 1)).mul (hm0.eval P.advice))
  have hsecond : Counts (id : List Bool → List Bool) (fun w => second w.length) :=
    (idn.eval q).add ((idn.eval time).add ((idn.eval time).mul (hm0.eval P.proofSize)))
  refine UniformTwo.padded hfirst hsecond test ?_ ?_
  · intro X s w u v hw hu hv
    have hm := hw.length.eval cap
    have hT := hw.length.eval time
    have hp := hw.length.eval p
    have hq := hw.length.eval q
    have hps := hm.eval P.proofSize
    obtain ⟨hx, ha⟩ := Writes.blocks (n := fun z => P.length (cap.eval (w z).length)) hp hu
    obtain ⟨hy, hrest⟩ := Writes.blocks
      (n := fun z => time.eval (w z).length + time.eval (w z).length * P.proofSize.eval (cap.eval (w z).length))
      hq hv
    obtain ⟨hans, hprf⟩ := Writes.blocks
      (n := fun z => time.eval (w z).length * P.proofSize.eval (cap.eval (w z).length))
      hT hrest
    have hin : Writes s (fun z => beforeInput (beforeInput (w z) (readPair (u z)).1) (readPair (v z)).1) :=
      (hw.pair hx).pair hy
    have hc := traceCertified_writer M P hm _ ha hT hin _ hans _ hprf
    have hrep := (Batch.result_writer M hin hans true).eq fun _ => rfl
    exact hc.not.or hrep
  · intro w
    rw [(hL w).2]
    let n := w.length
    let m := cap.eval n
    let T := time.eval n
    have in_len (x : Transcript (p.eval n)) (y : Transcript (q.eval n)) :
        (beforeInput (beforeInput w x) y).length = inLen.eval n := by
      simp only [inLen, uLen, beforeInput, frame, List.length_append, ThresholdEncoding.unary_length,
        List.length_ofFn, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, n]
      omega
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha⟩ := AdviceTable.exists_exact ok m
      obtain ⟨u, hu⟩ := pair_onto_bits (p.eval n) (P.length m) (x, a)
      refine ⟨u, fun v => ?_⟩
      simp only [test, hu, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hc : traceCertified M P m a T (beforeInput (beforeInput w x) (readPair v).1)
          (readPair (readPair v).2).1 (readPair (readPair v).2).2 = true
      · right
        exact traceCertified_report (hx (readPair v).1)
          (fun z b ev hev => by
            have fit : z.length ≤ m := by
              by_contra hlt; simp [AdviceTable.check, hlt] at hev
            exact (ha z fit b).mp ⟨ev, hev⟩) hc
      · exact Or.inl (Bool.eq_false_iff.mpr hc)
    · rintro ⟨u, hu⟩
      let x := (readPair (m := p.eval n) (n := P.length m) u).1
      let a := (readPair (m := p.eval n) (n := P.length m) u).2
      refine ⟨x, fun y => ?_⟩
      obtain ⟨b, hb⟩ := (hL w).1 x y
      obtain ⟨d, ran, stop, out⟩ := hb
      obtain ⟨qs, k, hk, tr⟩ := TraceWithin.of_run M.queryAt ran
      have cov : ∀ z ∈ qs, ∃ ev, P.check m a z (characteristic O z) ev = true := by
        intro z hz
        apply all m a z
        have hlen := query_len_le_of_trace tr hz
        rw [in_len] at hlen
        have hmul : k * BitOracleRepeat.growth M ≤ time.eval n * BitOracleRepeat.growth M :=
          Nat.mul_le_mul_right (BitOracleRepeat.growth M) hk
        have hcap : m = inLen.eval n + time.eval n * BitOracleRepeat.growth M := by
          simp only [m, cap, eval_add, eval_mul, eval_C]
        rw [hcap]
        exact hlen.trans (Nat.add_le_add_left hmul _)
      obtain ⟨ans, prf, hcert, hrep⟩ := traceCertified_honest tr hk stop cov
      obtain ⟨tail, htail⟩ := pair_onto_bits T (T * P.proofSize.eval m) (ans, prf)
      obtain ⟨v, hv⟩ := pair_onto_bits (q.eval n) (T + T * P.proofSize.eval m) (y, tail)
      have hv' := hu v
      dsimp only [test] at hv'
      rw [hv, htail] at hv'
      change (!traceCertified M P m a T (beforeInput (beforeInput w x) y) ans prf ||
        report M (replay M (beforeInput (beforeInput w x) y) (List.ofFn ans))) = true at hv'
      rw [hcert, Bool.not_true, Bool.false_or] at hv'
      rw [hrep, report, out] at hv'
      change b = true at hv'
      subst hv'
      exact returns_of_trace tr hk stop |> fun hr => by rwa [out] at hr

end ReplayHelpers

section AMPerfect

private theorem reindex_event {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) :
    eventCount X (fun x => P (e x)) = eventCount Y P := by
  rw [eventCount_card, eventCount_card]
  exact Nat.card_congr (e.subtypeEquiv (p := fun x => P (e x)) (q := P) (fun _ => Iff.rfl))

private def bitsEquivTape (c : Nat) : Tape c ≃ Transcript c :=
  Equiv.arrowCongr (Equiv.refl _) (coinCode.symm.trans finTwoEquiv)

private def blocksEquivTape (k c : Nat) : (Fin k → Tape c) ≃ Transcript (k * c) :=
  (Equiv.piCongrRight fun _ => bitsEquivTape c).trans
    ((Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))

private theorem xor_equiv_mul {k c : Nat} (g s : Fin k → Tape c) (l : Fin k) (idx : Fin c) :
    Bool.xor (readTable (blocksEquivTape k c g) l idx) (readTable (blocksEquivTape k c s) l idx) =
      bitsEquivTape c ((g * s) l) idx := by
  have hr (x : Fin k → Tape c) : readTable (blocksEquivTape k c x) l idx = bitsEquivTape c (x l) idx := by
    simp [readTable, blocksEquivTape]
  rw [hr, hr]
  change Bool.xor (finTwoEquiv (coinCode.symm (g l idx)))
    (finTwoEquiv (coinCode.symm (s l idx))) =
    finTwoEquiv (AdaptiveSATBlocks.coinCode.symm (g l idx * s l idx))
  rw [AdaptiveTapeXorTM.encode_product]

theorem fgm_majority_gap {c : Nat} (g : Tape c → Bool) (ans : Bool)
    (herr : 3 * eventCount (Tape c) (fun u => g u ≠ ans) ≤
      Fintype.card (Tape c)) :
    let H := Fin (2 * fgmK c) → Tape c
    let A := majorityAccept g (fgmK c)
    (ans = true → Fintype.card H * (Fintype.card H - A.card) ^ fgmT c < Fintype.card H ^ fgmT c) ∧
    (ans = false → 2 * (fgmT c * A.card) ≤ Fintype.card H) := by
  classical
  intro H A
  let m := c + 100
  have hm : 100 ≤ m := by omega
  have hcm : c < m := by omega
  have hcut : (m : ℝ) ^ 2 * (8 / 9 : ℝ) ^ m < 1 / 3 := amplify_explicit_cutoff m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hpm : (8 / 9 : ℝ) ^ m < 1 / 3 := by
    have : (8 / 9 : ℝ) ^ m ≤ (m : ℝ) ^ 2 * (8 / 9 : ℝ) ^ m := by
      exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (one_le_pow₀ hm1) (by positivity))
    linarith
  have hpk : (8 / 9 : ℝ) ^ fgmK c = ((8 / 9 : ℝ) ^ m) ^ 2 := by
    rw [fgmK, mul_comm, pow_mul]
  have hbound := independent_majority_failure (fun u => g u ≠ ans) (fgmK c) herr
  have hcardH : Fintype.card H = Fintype.card (Tape c) ^ (2 * fgmK c) := by
    simp [H]
  rw [← Nat.cast_pow, ← hcardH] at hbound
  have hpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
  have hcomp : ∀ h1 : ans = true, Fintype.card H - A.card ≤
        eventCount H (fun ts => fgmK c ≤ repetitionErrors (fun u => g u ≠ true) ts) := by
    intro _
    have hsdiff : Fintype.card H - A.card = eventCount H (fun ts => ts ∉ A) := by
      have hs := Finset.card_sdiff_of_subset (Finset.subset_univ A)
      rw [Finset.card_univ] at hs
      rw [← hs, eventCount]
      congr 1; ext ts; simp
    rw [hsdiff]
    apply eventCount_mono
    intro ts hts
    have half : repetitionErrors (fun u => g u = true) ts ≤ fgmK c := by
      simpa [A, majorityAccept] using hts
    have tot : repetitionErrors (fun u => g u = true) ts +
        repetitionErrors (fun u => g u ≠ true) ts = 2 * fgmK c := by
      unfold repetitionErrors
      rw [← Finset.sum_add_distrib]
      calc _ = ∑ _ : Fin (2 * fgmK c), (1 : Nat) :=
            Finset.sum_congr rfl fun i _ => by cases eg : g (ts i) <;> simp [indicator, eg]
        _ = _ := by simp
    omega
  constructor
  · rintro rfl
    have hlost : ((Fintype.card H - A.card : Nat) : ℝ) ≤ (Fintype.card H : ℝ) / 3 := by
      have h1 : ((Fintype.card H - A.card : Nat) : ℝ) ≤ (8 / 9 : ℝ) ^ fgmK c * Fintype.card H :=
        (Nat.cast_le.mpr (hcomp rfl)).trans hbound
      set rm : ℝ := (8 / 9 : ℝ) ^ m
      have hrm0 : 0 ≤ rm := by positivity
      have h2 : rm ^ 2 ≤ 1 / 3 := by nlinarith only [hpm, hrm0]
      rw [hpk] at h1
      nlinarith only [h1, h2, hpos]
    have hsz : Fintype.card H ≤ 2 ^ fgmT c := by
      have hc : Fintype.card (Tape c) = 2 ^ c := by
        rw [Fintype.card_congr (bitsEquivTape c)]; simp [Transcript]
      rw [hcardH, hc, ← pow_mul, mul_comm c, show fgmT c = 2 * fgmK c * c + 1 from rfl]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have hlt : (Fintype.card H : ℝ) * ((Fintype.card H - A.card : Nat) : ℝ) ^ fgmT c <
        (Fintype.card H : ℝ) ^ fgmT c := by
      set ch : ℝ := (Fintype.card H : ℝ)
      set lo : ℝ := ((Fintype.card H - A.card : Nat) : ℝ)
      set tt : Nat := fgmT c
      have hlo0 : 0 ≤ lo := Nat.cast_nonneg _
      have hch0 : 0 ≤ ch := hpos.le
      have hszR : ch ≤ (2 : ℝ) ^ tt := by
        simpa [ch, Nat.cast_pow] using (Nat.cast_le (α := ℝ).mpr hsz)
      have h1 : ch * lo ^ tt ≤ (2 : ℝ) ^ tt * (ch / 3) ^ tt :=
        mul_le_mul hszR (pow_le_pow_left₀ hlo0 hlost tt) (pow_nonneg hlo0 tt) (pow_nonneg (by norm_num) tt)
      have h2 : (2 : ℝ) ^ tt * (ch / 3) ^ tt = (2 / 3 : ℝ) ^ tt * ch ^ tt := by
        rw [div_eq_mul_inv, mul_pow, div_eq_mul_inv, mul_pow]; ring
      have h3 : (2 / 3 : ℝ) ^ tt * ch ^ tt < 1 * ch ^ tt :=
        mul_lt_mul_of_pos_right (pow_lt_one₀ (by norm_num) (by norm_num) (by simp [tt, fgmT])) (pow_pos hpos tt)
      linarith only [h1, h2, h3]
    exact_mod_cast hlt
  · rintro rfl
    have hA : A.card ≤
        eventCount H (fun ts => fgmK c ≤ repetitionErrors (fun u => g u ≠ false) ts) := by
      have eqA : A.card = eventCount H (fun ts => fgmK c < repetitionErrors (fun u => g u = true) ts) := by
        unfold A majorityAccept eventCount; congr 1; ext ts; simp
      rw [eqA]
      apply eventCount_mono
      intro ts hts
      have : (fun u => g u ≠ false) = fun u => g u = true := funext fun u => propext (by simp)
      rw [this]; exact hts.le
    have htNat : fgmT c ≤ 4 * m ^ 2 := by
      have hm_eq : m = c + 100 := rfl
      simp only [fgmT, fgmD, fgmK]
      rw [hm_eq]; nlinarith only [Nat.zero_le c]
    have htR : (fgmT c : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast htNat
    have hAR : (A.card : ℝ) ≤ (8 / 9 : ℝ) ^ fgmK c * Fintype.card H :=
      (Nat.cast_le.mpr hA).trans hbound
    set rm : ℝ := (8 / 9 : ℝ) ^ m
    have hrm0 : 0 ≤ rm := by positivity
    have hsmall : 2 * ((fgmT c : ℝ) * rm ^ 2) ≤ 1 := by
      have h1 : (fgmT c : ℝ) * rm ^ 2 ≤ 4 * ((m : ℝ) ^ 2 * rm) * rm := by
        have := mul_le_mul_of_nonneg_right htR (show 0 ≤ rm ^ 2 by positivity)
        linarith only [this]
      nlinarith only [h1, hcut, hpm, hrm0]
    rw [hpk] at hAR
    have hle : (2 : ℝ) * ((fgmT c : ℝ) * A.card) ≤ Fintype.card H := by
      set ch : ℝ := (Fintype.card H : ℝ)
      set ac : ℝ := (A.card : ℝ)
      set tr : ℝ := (fgmT c : ℝ)
      have htr0 : 0 ≤ tr := Nat.cast_nonneg _
      have hch0 : 0 ≤ ch := hpos.le
      have h1 : tr * ac ≤ tr * rm ^ 2 * ch := by
        have := mul_le_mul_of_nonneg_left hAR htr0
        linarith only [this]
      have h2 : 2 * (tr * ac) ≤ (2 * (tr * rm ^ 2)) * ch := by linarith only [h1]
      have h3 : (2 * (tr * rm ^ 2)) * ch ≤ 1 * ch := mul_le_mul_of_nonneg_right hsmall hch0
      linarith only [h2, h3]
    exact_mod_cast hle

private theorem fgmTest_exists_iff {c p : Nat} (f : Transcript c → Transcript p → Bool)
    (coins : Transcript (fgmCoins c)) :
    let acc : Transcript c → Bool :=
      fun u => @decide (∃ y, f u y = true) (Classical.propDecidable _)
    (∃ proof, fgmTest c p f coins proof = true) ↔
      ∃ shifts : Fin (fgmT c) → Transcript (fgmD c),
        ∀ i : Fin (fgmR c), ∃ j : Fin (fgmT c),
          fgmK c < ∑ l : Fin (2 * fgmK c),
            if acc (fun idx =>
              Bool.xor (readTable (readTable coins i) l idx)
                (readTable (shifts j) l idx)) then 1 else 0 := by
  intro acc
  constructor
  · rintro ⟨proof, hp⟩
    let sp := readPair (m := fgmT c * fgmD c) (n := fgmR c * (fgmT c * (2 * fgmK c * p))) proof
    refine ⟨readTable sp.1, fun i => ?_⟩
    have hpi : decide (∃ j : Fin (fgmT c), _) = true :=
      (List.all_eq_true.mp hp) _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    obtain ⟨j, hj⟩ := of_decide_eq_true hpi
    refine ⟨j, hj.trans_le (Finset.sum_le_sum fun l _ => ?_)⟩
    have hpt : ∀ (u : Transcript c) (y : Transcript p),
        (if f u y = true then 1 else 0) ≤ if acc u = true then 1 else 0 := by
      intro u y
      cases hf : f u y
      · exact Nat.zero_le _
      · have ha : acc u = true := @decide_eq_true _ (Classical.propDecidable _) ⟨y, hf⟩
        rw [ha]
    exact hpt _ _
  · rintro ⟨shifts, hs⟩
    obtain ⟨sbits, hsbits⟩ := table_onto_bits (fgmT c) (fgmD c) shifts
    let pick (i : Fin (fgmR c)) (j : Fin (fgmT c)) (l : Fin (2 * fgmK c)) : Transcript p :=
      let u : Transcript c := fun idx =>
        Bool.xor (readTable (readTable coins i) l idx) (readTable (shifts j) l idx)
      if h : ∃ y, f u y = true then h.choose else fun _ => false
    have hwij : ∀ i j, ∃ w : Transcript (2 * fgmK c * p), readTable w = pick i j :=
      fun i j => table_onto_bits _ _ (pick i j)
    choose wij hwij using hwij
    have hwi : ∀ i, ∃ w : Transcript (fgmT c * (2 * fgmK c * p)), readTable w = wij i :=
      fun i => table_onto_bits _ _ (wij i)
    choose wi hwi using hwi
    obtain ⟨wbits, hwbits⟩ := table_onto_bits (fgmR c) _ wi
    obtain ⟨proof, hproof⟩ := pair_onto_bits (fgmT c * fgmD c) _ (sbits, wbits)
    refine ⟨proof, ?_⟩
    unfold fgmTest
    rw [List.all_eq_true]
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    dsimp only [id_eq]
    rw [hproof, hsbits, hwbits, hwi]
    refine decide_eq_true ?_
    obtain ⟨j, hj⟩ := hs i
    refine ⟨j, ?_⟩
    rw [hwij]
    refine hj.trans_le (Finset.sum_le_sum fun l _ => ?_)
    have hpt : ∀ (u : Transcript c), (if acc u = true then 1 else 0) ≤
        if f u (if h : ∃ y, f u y = true then h.choose else fun _ => false) = true then 1 else 0 := by
      intro u
      by_cases h : ∃ y, f u y = true
      · rw [dite_eq_left_of_eq_true (eq_true h), h.choose_spec]; cases acc u <;> simp
      · have ha : acc u = false := @decide_eq_false _ (Classical.propDecidable _) h
        rw [ha]; exact Nat.zero_le _
    exact hpt _

/-- Pointwise FGMSTZ perfect-completeness amplification: turns any `(c, p)`
`AM` test with two-sided error `≤ 1/3` into one with completeness `1` and
soundness error `≤ 1/4`. -/
theorem fgmTest_correct {c p : Nat} (f : Transcript c → Transcript p → Bool) (ans : Bool)
    (herr : 3 * eventCount (Transcript c) (fun u =>
        (@decide (∃ y, f u y = true) (Classical.propDecidable _)) ≠ ans) ≤
      Fintype.card (Transcript c)) :
    (ans = true → ∀ coins, ∃ proof, fgmTest c p f coins proof = true) ∧
    (ans = false → 4 * eventCount (Transcript (fgmCoins c))
      (fun coins => ∃ proof, fgmTest c p f coins proof = true) ≤
        Fintype.card (Transcript (fgmCoins c))) := by
  classical
  let acc : Transcript c → Bool := fun u => @decide (∃ y, f u y = true) (Classical.propDecidable _)
  let g : Tape c → Bool := fun u => acc (bitsEquivTape c u)
  let H := Fin (2 * fgmK c) → Tape c
  let A := majorityAccept g (fgmK c)
  let eH : H ≃ Transcript (fgmD c) := blocksEquivTape (2 * fgmK c) c
  have herr' : 3 * eventCount (Tape c) (fun u => g u ≠ ans) ≤
      Fintype.card (Tape c) := by
    rw [reindex_event (bitsEquivTape c) (fun u => acc u ≠ ans),
      Fintype.card_congr (bitsEquivTape c)]
    exact herr
  obtain ⟨hYes, hNo⟩ := fgm_majority_gap g ans herr'
  have mem_iff (x s : H) :
      x * s ∈ A ↔ fgmK c < ∑ l : Fin (2 * fgmK c),
        if acc (fun idx => Bool.xor (readTable (eH x) l idx) (readTable (eH s) l idx))
        then 1 else 0 := by
    simp only [A, majorityAccept, Finset.mem_filter, Finset.mem_univ, true_and, repetitionErrors]
    refine iff_of_eq (congrArg (fgmK c < ·) (Finset.sum_congr rfl fun l _ => ?_))
    have hx : (fun idx => Bool.xor (readTable (eH x) l idx) (readTable (eH s) l idx)) =
        bitsEquivTape c ((x * s) l) := funext (xor_equiv_mul x s l)
    rw [hx]
    change indicator (g ((x * s) l) = true) 1 = if g ((x * s) l) = true then 1 else 0
    cases eg : g ((x * s) l) <;> simp [indicator]
  constructor
  · intro ht coins
    obtain ⟨shifts, hcov⟩ := loud_acceptance_has_cover A (fgmT c) (hYes ht)
    refine (fgmTest_exists_iff f coins).mpr ?_
    refine ⟨fun j => eH (shifts j), fun i => ?_⟩
    obtain ⟨j, hj⟩ := hcov (eH.symm (readTable coins i))
    refine ⟨j, ?_⟩
    have hm := (mem_iff (eH.symm (readTable coins i)) (shifts j)).mp hj
    rwa [eH.apply_symm_apply] at hm
  · intro hf
    have hA := hNo hf
    let bad (s : Fin (fgmT c) → H) (x : H) : Prop := ∃ j, x * s j ∈ A
    have hbad_rate (s : Fin (fgmT c) → H) : 2 * eventCount H (bad s) ≤ Fintype.card H := by
      have hunion : eventCount H (bad s) ≤ ∑ _j : Fin (fgmT c), A.card := by
        let part (j : Fin (fgmT c)) :=
          @Finset.filter H (fun x => x * s j ∈ A) (fun _ => Classical.propDecidable _) Finset.univ
        have heq : @Finset.filter H (bad s) (fun _ => Classical.propDecidable _) Finset.univ =
            Finset.univ.biUnion part := by ext x; simp [part, bad]
        have hbi : eventCount H (bad s) ≤ ∑ j : Fin (fgmT c), (part j).card := by
          unfold eventCount; rw [heq]; exact Finset.card_biUnion_le
        refine hbi.trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
        let eqv : {x : H // x * s j ∈ A} ≃ A :=
          { toFun := fun x => ⟨x.val * s j, x.property⟩
            invFun := fun y => ⟨y.val * (s j)⁻¹, by have hy := y.property; rwa [inv_mul_cancel_right]⟩
            left_inv := fun x => Subtype.ext (mul_inv_cancel_right x.val (s j))
            right_inv := fun y => Subtype.ext (inv_mul_cancel_right y.val (s j)) }
        change eventCount H (fun x => x * s j ∈ A) = A.card
        rw [eventCount_card, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hunion
      exact (Nat.mul_le_mul_left 2 hunion).trans hA
    let eR : (Fin (fgmR c) → H) ≃ Transcript (fgmCoins c) :=
      (Equiv.piCongrRight fun _ => eH).trans
        ((Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))
    have hrep := repeated_union 2 (fgmR c) bad hbad_rate
    have hsub : ∀ gs : Fin (fgmR c) → H,
        (∃ proof, fgmTest c p f (eR gs) proof = true) → ∃ s, ∀ i, bad s (gs i) := by
      intro gs hgs
      obtain ⟨sh, hsh⟩ := (fgmTest_exists_iff f (eR gs)).mp hgs
      refine ⟨fun j => eH.symm (sh j), fun i => ?_⟩
      obtain ⟨j, hj⟩ := hsh i
      have hgi : readTable (m := fgmR c) (n := fgmD c) (eR gs) i = eH (gs i) := by
        funext idx
        change Function.uncurry ((Equiv.piCongrRight fun _ => eH) gs)
          (finProdFinEquiv.symm (finProdFinEquiv (i, idx))) = eH (gs i) idx
        rw [finProdFinEquiv.symm_apply_apply]; rfl
      refine ⟨j, (mem_iff (gs i) (eH.symm (sh j))).mpr ?_⟩
      have hsum_eq : ∀ d : Transcript (fgmD c),
          d = readTable (m := fgmR c) (n := fgmD c) (eR gs) i →
          fgmK c < ∑ l : Fin (2 * fgmK c),
            if acc (fun idx => readTable d l idx ^^ readTable (sh j) l idx) = true then 1 else 0 := by
        rintro _ rfl; exact hj
      rw [eH.apply_symm_apply]
      exact hsum_eq (eH (gs i)) hgi.symm
    have hcnt := (Nat.mul_le_mul_left _ (eventCount_mono hsub)).trans hrep
    have hcardS : Fintype.card (Fin (fgmT c) → H) = 2 ^ (fgmD c * fgmT c) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr eH]
      simp [Transcript, ← pow_mul]
    have hpow : 2 ^ fgmR c = 2 ^ (fgmD c * fgmT c) * 4 := by
      rw [fgmR, pow_add]; norm_num
    rw [hcardS, hpow, mul_assoc] at hcnt
    have hle := Nat.le_of_mul_le_mul_left hcnt (by positivity)
    rw [← reindex_event eR (fun coins => ∃ proof, fgmTest c p f coins proof = true),
      ← Fintype.card_congr eR]
    simpa [Fintype.card_fun, Fintype.card_fin] using hle

theorem fgm_counts {X : Type} {s : X → List Bool} {c p : X → Nat}
    (hc : Counts s c) (hp : Counts s p) :
    Counts s (fun a => fgmCoins (c a)) ∧ Counts s (fun a => fgmProof (c a) (p a)) := by
  let K := (Counts.constant s 2).mul (hc.add (Counts.constant s 100))
  let twoK := (Counts.constant s 2).mul K
  let D := twoK.mul hc
  let T := D.add (Counts.constant s 1)
  let R := (D.mul T).add (Counts.constant s 2)
  exact ⟨R.mul D, (T.mul D).add (R.mul (T.mul (twoK.mul hp)))⟩

set_option maxHeartbeats 800000 in
theorem fgmTest_writer {X : Type} {src : X → List Bool} {c p : X → Nat}
    (hc : Counts src c) (hp : Counts src p)
    (f : (a : X) → Transcript (c a) → Transcript (p a) → Bool)
    (hf : ∀ {Y : Type} {t : Y → List Bool} (u : Y → X)
      (r : ∀ y, Transcript (c (u y))) (w : ∀ y, Transcript (p (u y))),
      Writes t (fun y => src (u y)) → Writes t (fun y => List.ofFn (r y)) →
      Writes t (fun y => List.ofFn (w y)) → Tests t (fun y => f (u y) (r y) (w y)))
    (coins : ∀ a, Transcript (fgmCoins (c a))) (hcoins : Writes src (fun a => List.ofFn (coins a)))
    (proof : ∀ a, Transcript (fgmProof (c a) (p a))) (hproof : Writes src (fun a => List.ofFn (proof a))) :
    Tests src (fun a => fgmTest (c a) (p a) (f a) (coins a) (proof a)) := by
  let K := fun a => fgmK (c a)
  let twoK := fun a => 2 * fgmK (c a)
  let D := fun a => fgmD (c a)
  let T := fun a => fgmT (c a)
  let R := fun a => fgmR (c a)
  have hK : Counts src K := (Counts.constant src 2).mul (hc.add (Counts.constant src 100))
  have htwoK : Counts src twoK := (Counts.constant src 2).mul hK
  have hD : Counts src D := htwoK.mul hc
  have hT : Counts src T := hD.add (Counts.constant src 1)
  have hR : Counts src R := (hD.mul hT).add (Counts.constant src 2)
  have hblk : Counts src (fun a => twoK a * p a) := htwoK.mul hp
  have htblk : Counts src (fun a => T a * (twoK a * p a)) := hT.mul hblk
  obtain ⟨hsh, hwits⟩ := Writes.blocks (n := fun a => R a * (T a * (twoK a * p a)))
    (hT.mul hD) hproof
  refine Tests.allBits hR _ ?_
  have hsrc1 := (Writes.input src).row R
  have hc1 := hc.row R; have hp1 := hp.row R; have hK1 := hK.row R
  have htwoK1 := htwoK.row R; have hD1 := hD.row R; have hT1 := hT.row R
  have hblk1 := hblk.row R; have htblk1 := htblk.row R
  have hg := Writes.subrow (m := fun z : Rows R => R z.1) hD1 (hcoins.row R) (fun z => z.2)
    (Counts.column src R)
  have hwi := Writes.subrow (m := fun z : Rows R => R z.1) htblk1 (hwits.row R) (fun z => z.2)
    (Counts.column src R)
  refine (Tests.some hT1 (fun z j => decide (K z.1 <
      ∑ l : Fin (twoK z.1),
        if f z.1 (fun idx => Bool.xor
            (readTable (readTable (coins z.1) z.2) l idx)
            (readTable (readTable (readPair (proof z.1)).1 j) l idx))
          (readTable (readTable (readTable (readPair (proof z.1)).2 z.2) j) l) = true
        then 1 else 0)) ?_).same fun z => by
    simp only [decide_eq_true_eq]; rfl
  have hsrc2 := hsrc1.row (fun z : Rows R => T z.1)
  let TT := fun z : Rows R => T z.1
  have hc2 := hc1.row TT; have hp2 := hp1.row TT; have hK2 := hK1.row TT
  have htwoK2 := htwoK1.row TT; have hD2 := hD1.row TT; have hblk2 := hblk1.row TT
  have hsh2 := (hsh.row R).row TT
  have hs := Writes.subrow (m := fun z : Rows TT => T z.1.1) hD2 hsh2 (fun z => z.2)
    (Counts.column _ TT)
  have hwij := Writes.subrow (m := fun z : Rows TT => T z.1.1) hblk2 (hwi.row TT) (fun z => z.2)
    (Counts.column _ TT)
  have hg2 := hg.row TT
  let LL := fun z : Rows TT => twoK z.1.1
  have hsum : Counts (rowInput (rowInput src R) TT)
      (fun z => ∑ l : Fin (twoK z.1.1),
        if f z.1.1 (fun idx => Bool.xor
            (readTable (readTable (coins z.1.1) z.1.2) l idx)
            (readTable (readTable (readPair (proof z.1.1)).1 z.2) l idx))
          (readTable (readTable (readTable (readPair (proof z.1.1)).2 z.1.2) z.2) l) = true
        then 1 else 0) := by
    have hfilt := htwoK2.filter
      (fun (z : Rows TT) l => f z.1.1
        (fun idx => Bool.xor
          (readTable (readTable (coins z.1.1) z.1.2) l idx)
          (readTable (readTable (readPair (proof z.1.1)).1 z.2) l idx))
        (readTable (readTable (readTable (readPair (proof z.1.1)).2 z.1.2) z.2) l)) (by
      have hsrc3 := hsrc2.row LL
      have hc3 := hc2.row LL; have hp3 := hp2.row LL
      have hgl := Writes.subrow (m := fun z : Rows LL => twoK z.1.1.1) hc3 (hg2.row LL)
        (fun z => z.2) (Counts.column _ LL)
      have hsl := Writes.subrow (m := fun z : Rows LL => twoK z.1.1.1) hc3 (hs.row LL)
        (fun z => z.2) (Counts.column _ LL)
      have hyl := Writes.subrow (m := fun z : Rows LL => twoK z.1.1.1) hp3 (hwij.row LL)
        (fun z => z.2) (Counts.column _ LL)
      let CC := fun z : Rows LL => c z.1.1.1
      have hxor := Writes.digits hc3
        (fun (z : Rows LL) idx => Bool.xor
          (readTable (readTable (coins z.1.1.1) z.1.1.2) z.2 idx)
          (readTable (readTable (readPair (proof z.1.1.1)).1 z.1.2) z.2 idx))
        ((Tests.digit (hgl.row CC) (fun z => z.2) (Counts.column _ CC)).xor
          (Tests.digit (hsl.row CC) (fun z => z.2) (Counts.column _ CC)))
      exact hf (fun (z : Rows LL) => z.1.1.1) _ _ hsrc3 hxor hyl)
    exact hfilt
  exact (hK2.lt hsum).same fun _ => rfl

/-- FGMSTZ theorem: `AM` equals `AM` with perfect completeness and soundness
error at most `1/4`. -/
theorem am_to_perfect {L : List Bool → Prop} (h : InAM L) : InAMPerfect L := by
  obtain ⟨V, c, p, hL⟩ := h
  let idn := (Writes.input (id : List Bool → List Bool)).length
  obtain ⟨hc', hp'⟩ := fgm_counts (idn.eval c) (idn.eval p)
  obtain ⟨C, hC⟩ := unary_bound (f := fun n => fgmCoins (c.eval n)) hc'
  obtain ⟨P, hP⟩ := unary_bound (f := fun n => fgmProof (c.eval n) (p.eval n)) hp'
  let f (w : List Bool) (r : Transcript (c.eval w.length)) (y : Transcript (p.eval w.length)) : Bool :=
    decide (V.generate (frame (beforeInput w r) (List.ofFn y)) = [true])
  let Dom := Σ w : List Bool, Transcript (C.eval w.length) × Transcript (P.eval w.length)
  let src (a : Dom) := frame (beforeInput a.1 a.2.1) (List.ofFn a.2.2)
  obtain ⟨hwr, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
    (r := fun a => List.ofFn a.2.2) (Writes.input src)
  obtain ⟨hw, hr⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2.1) hwr
  obtain ⟨hc1, hp1⟩ := fgm_counts (hw.length.eval c) (hw.length.eval p)
  have hr' := prefix_writer hc1 (fun a => hC a.1.length) (fun a => a.2.1) hr
  have hy' := prefix_writer hp1 (fun a => hP a.1.length) (fun a => a.2.2) hy
  obtain ⟨W, hW⟩ := fgmTest_writer (hw.length.eval c) (hw.length.eval p)
    (fun a => f a.1)
    (fun u r y hu hr0 hy0 =>
      (((hw.pull u hu).pair hr0).pair hy0 |>.map (g := V.generate) ⟨V, rfl⟩).equalWord
        (Writes.fixed _ [true]))
    _ hr' _ hy'
  refine ⟨W, C, P, fun w => ?_⟩
  have hiff (r : Transcript (C.eval w.length)) :
      amAccepts W C P w r ↔
        ∃ y, fgmTest (c.eval w.length) (p.eval w.length) (f w)
          (padCoinPrefix (hC w.length) r) y = true := by
    unfold amAccepts
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨padCoinPrefix (hP w.length) y, ?_⟩
      have e := hW ⟨w, r, y⟩
      simp only [src] at e
      rw [e, List.cons.injEq] at hy
      exact hy.1
    · rintro ⟨y, hy⟩
      obtain ⟨y', rfl⟩ := prefix_onto (hP w.length) y
      refine ⟨y', ?_⟩
      have e := hW ⟨w, r, y'⟩
      simp only [src] at e
      rw [e, hy]
  constructor
  · intro hLw r
    rw [hiff]
    refine (fgmTest_correct (f w) true ?_).1 rfl _
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun u hu => ?_)).trans ((hL w).1 hLw)
    intro ⟨y, hy⟩
    apply hu
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨y, by simp [f, hy]⟩
  · intro hnLw
    have h0 := (fgmTest_correct (f w) false ?_).2 rfl
    · refine (Nat.mul_le_mul_left 4 (eventCount_mono fun r hr => (hiff r).mp hr)).trans ?_
      exact RandomQuery.prefix_bound (hC w.length) _ 4 h0
    · refine (Nat.mul_le_mul_left 3 (eventCount_mono fun u hu => ?_)).trans ((hL w).2 hnLw)
      have he : ∃ y, f w u y = true := by
        by_contra hn
        exact hu (@decide_eq_false _ (Classical.propDecidable _) hn)
      obtain ⟨y, hy⟩ := he
      exact ⟨y, by simpa [f] using hy⟩

theorem am_perfect_to_am {L : List Bool → Prop} (h : InAMPerfect L) : InAM L := by
  obtain ⟨V, c, p, hL⟩ := h
  refine ⟨V, c, p, fun w => ⟨fun hLw => ?_, fun hnLw => ?_⟩⟩
  · have : (fun r => ¬ amAccepts V c p w r) = fun _ => False :=
      funext fun r => propext (iff_false_intro (not_not.mpr ((hL w).1 hLw r)))
    rw [this]; simp [eventCount]
  · exact (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)).trans ((hL w).2 hnLw)

theorem am_inter_coam_perfect {L : List Bool → Prop} (h : InAMInterCoAM L) :
    InAMInterCoAMPerfect L :=
  ⟨am_to_perfect h.1, am_to_perfect h.2⟩

/-- Schöning's lowness theorem: every language in `AM ∩ coAM` is low for `Σ₂^p`. -/
theorem am_inter_coam_low_sigma_two {O : List Bool → Prop} (h : InAMInterCoAM O) :
    LowForSigmaTwo O := by
  obtain ⟨⟨V₁, c₁, p₁, h₁⟩, ⟨V₀, c₀, p₀, h₀⟩⟩ := am_inter_coam_perfect h
  let c (n : Nat) := c₁.eval n + c₀.eval n
  let p (n : Nat) := p₁.eval n + p₀.eval n
  let k (n : Nat) := n + 2
  let d (n : Nat) := k n * c n
  let m (n : Nat) := k n * p n
  have lc₁ (n : Nat) : c₁.eval n ≤ c n := Nat.le_add_right _ _
  have lc₀ (n : Nat) : c₀.eval n ≤ c n := Nat.le_add_left _ _
  have lp₁ (n : Nat) : p₁.eval n ≤ p n := Nat.le_add_right _ _
  have lp₀ (n : Nat) : p₀.eval n ≤ p n := Nat.le_add_left _ _
  let test (w : List Bool) (b : Bool) (t : Transcript (d w.length)) (y : Transcript (m w.length)) : Bool :=
    (List.ofFn fun i : Fin (k w.length) =>
      let ri := readTable (m := k w.length) (n := c w.length) t i
      let yi := readTable (m := k w.length) (n := p w.length) y i
      if b then
        decide (V₁.generate (frame (beforeInput w (padCoinPrefix (lc₁ _) ri))
          (List.ofFn (padCoinPrefix (lp₁ _) yi))) = [true])
      else
        decide (V₀.generate (frame (beforeInput w (padCoinPrefix (lc₀ _) ri))
          (List.ofFn (padCoinPrefix (lp₀ _) yi))) = [true])).all id
  let idn := (Writes.input (id : List Bool → List Bool)).length
  have hd : Counts (id : List Bool → List Bool) (fun w => d w.length) :=
    (idn.add (Counts.constant _ 2)).mul ((idn.eval c₁).add (idn.eval c₀))
  have hm : Counts (id : List Bool → List Bool) (fun w => m w.length) :=
    (idn.add (Counts.constant _ 2)).mul ((idn.eval p₁).add (idn.eval p₀))
  have hcov : ∃ R : AdviceTable, R.Correct O ∧ ShiftBatch.Covering R O := by
    refine ShiftBatch.covering_of_tests hd hm test ?_ ?_ ?_
    · intro X s w b t y hw hb ht hy
      let rk := fun z => k (w z).length
      have hk := hw.length.add (Counts.constant s 2)
      have hc := (hw.length.eval c₁).add (hw.length.eval c₀)
      have hp := (hw.length.eval p₁).add (hw.length.eval p₀)
      have col := Counts.column s rk
      have ri := Writes.subrow (m := fun z : Rows rk => rk z.1) (hc.row rk) (ht.row rk)
        (fun z => z.2) col
      have yi := Writes.subrow (m := fun z : Rows rk => rk z.1) (hp.row rk) (hy.row rk)
        (fun z => z.2) col
      have hw1 := hw.row rk
      have r1 := prefix_writer (hw1.length.eval c₁) (fun _ => lc₁ _) _ ri
      have r0 := prefix_writer (hw1.length.eval c₀) (fun _ => lc₀ _) _ ri
      have y1 := prefix_writer (hw1.length.eval p₁) (fun _ => lp₁ _) _ yi
      have y0 := prefix_writer (hw1.length.eval p₀) (fun _ => lp₀ _) _ yi
      have e1 := (((hw1.pair r1).pair y1).map (g := V₁.generate) ⟨V₁, rfl⟩).equalWord
        (Writes.fixed _ [true])
      have e0 := (((hw1.pair r0).pair y0).map (g := V₀.generate) ⟨V₀, rfl⟩).equalWord
        (Writes.fixed _ [true])
      have hbr : Tests (rowInput s rk) (fun z =>
          let ri := readTable (t z.1) z.2
          let yi := readTable (y z.1) z.2
          if b z.1 then
            decide (V₁.generate (frame (beforeInput (w z.1) (padCoinPrefix (lc₁ _) ri))
              (List.ofFn (padCoinPrefix (lp₁ _) yi))) = [true])
          else
            decide (V₀.generate (frame (beforeInput (w z.1) (padCoinPrefix (lc₀ _) ri))
              (List.ofFn (padCoinPrefix (lp₀ _) yi))) = [true])) :=
        (Writes.branch (hb.row rk) e1 e0).eq fun z => by
          cases eb : b z.1 <;> (simp only [eb, Bool.false_eq_true, ↓reduceIte, beforeInput]; exact congrArg (· :: []) (decide_eq_decide.mpr Iff.rfl))
      exact Tests.allBits hk _ hbr
    · intro w t
      let step (i : Fin (k w.length)) (yi : Transcript (p w.length)) : Bool :=
        if characteristic O w then
          decide (V₁.generate (frame (beforeInput w (padCoinPrefix (lc₁ _) (readTable t i)))
            (List.ofFn (padCoinPrefix (lp₁ _) yi))) = [true])
        else
          decide (V₀.generate (frame (beforeInput w (padCoinPrefix (lc₀ _) (readTable t i)))
            (List.ofFn (padCoinPrefix (lp₀ _) yi))) = [true])
      refine (exists_table_iff step).mpr ?_
      intro i
      cases eb : characteristic O w with
      | true =>
        have hOw : O w := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp eb
        obtain ⟨y, hy⟩ := (h₁ w).1 hOw (padCoinPrefix (lc₁ _) (readTable t i))
        obtain ⟨y', rfl⟩ := prefix_onto (lp₁ _) y
        exact ⟨y', by simp [step, eb, hy]⟩
      | false =>
        have hnOw : ¬ O w := (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mp eb
        obtain ⟨y, hy⟩ := (h₀ w).1 hnOw (padCoinPrefix (lc₀ _) (readTable t i))
        obtain ⟨y', rfl⟩ := prefix_onto (lp₀ _) y
        exact ⟨y', by simp [step, eb, hy]⟩
    · intro n
      classical
      let castCoin {a b : Nat} (e : a = b) (r : Transcript a) : Transcript b := e ▸ r
      let bad (x : Transcript n) (r : Transcript (c n)) : Prop :=
        let w := List.ofFn x
        if O w then
          amAccepts V₀ c₀ p₀ w (castCoin (congrArg c₀.eval List.length_ofFn.symm) (padCoinPrefix (lc₀ n) r))
        else
          amAccepts V₁ c₁ p₁ w (castCoin (congrArg c₁.eval List.length_ofFn.symm) (padCoinPrefix (lc₁ n) r))
      have hbad (x : Transcript n) : 2 * eventCount (Transcript (c n)) (bad x) ≤
          Fintype.card (Transcript (c n)) := by
        let w := List.ofFn x
        have hlen : n = w.length := List.length_ofFn.symm
        have hrate : ∀ {V : Generator} {cv pv : Polynomial Nat},
            (le : cv.eval n ≤ c n) →
            4 * eventCount (Transcript (cv.eval w.length)) (amAccepts V cv pv w) ≤
              Fintype.card (Transcript (cv.eval w.length)) →
            2 * eventCount (Transcript (c n)) (fun r =>
              amAccepts V cv pv w (castCoin (congrArg cv.eval hlen) (padCoinPrefix le r))) ≤
              Fintype.card (Transcript (c n)) := by
          intro V cv pv le h4
          have h2 : 2 * eventCount (Transcript (cv.eval w.length)) (amAccepts V cv pv w) ≤
              Fintype.card (Transcript (cv.eval w.length)) :=
            (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans h4
          have le' : cv.eval w.length ≤ c n := by rw [← hlen]; exact le
          have hpb := RandomQuery.prefix_bound le' (amAccepts V cv pv w) 2 h2
          have hcast_pad : ∀ {a b : Nat} (e : a = b) (la : a ≤ c n) (lb : b ≤ c n) (r : Transcript (c n)),
              castCoin e (padCoinPrefix la r) = padCoinPrefix lb r := by
            rintro a _ rfl la lb r; rfl
          simpa only [hcast_pad (congrArg cv.eval hlen) le le'] using hpb
        by_cases hOw : O w
        · simp only [bad, w, ite_eq_left hOw]
          exact hrate (lc₀ n) ((h₀ w).2 (not_not.mpr hOw))
        · simp only [bad, w, ite_eq_right hOw]
          exact hrate (lc₁ n) ((h₁ w).2 hOw)
      have hsz : Fintype.card (Transcript n) < 2 ^ k n := by
        simp only [Transcript, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, k]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      obtain ⟨ts, hts⟩ := fixed_tapes_avoid (k n) hsz bad hbad
      obtain ⟨t, ht⟩ := table_onto_bits (k n) (c n) ts
      refine ⟨t, fun w e b y hy => ?_⟩
      subst e
      have hmem : ∀ i, _ := fun i => (List.all_eq_true.mp hy) _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      obtain ⟨i, hi⟩ := hts w.get
      have hmi := hmem i
      rw [ht] at hmi
      have hwg : List.ofFn w.get = w := List.ofFn_get w
      have cast_get {cv : Polynomial Nat} (le : cv.eval w.length ≤ c w.length)
          (V : Generator) (pv : Polynomial Nat) (r : Transcript (c w.length)) :
          amAccepts V cv pv (List.ofFn w.get)
            (castCoin (congrArg cv.eval List.length_ofFn.symm) (padCoinPrefix le r)) ↔
          amAccepts V cv pv w (padCoinPrefix le r) := by
        have haux : ∀ (u : List Bool) (hu : w.length = u.length) (r : Transcript (cv.eval w.length)),
            u = w → (amAccepts V cv pv u (castCoin (congrArg cv.eval hu) r) ↔ amAccepts V cv pv w r) := by
          intro u hu r heq; subst heq; rfl
        exact haux (List.ofFn w.get) List.length_ofFn.symm (padCoinPrefix le r) hwg
      cases b with
      | true =>
        simp only [ite_true, id_eq, decide_eq_true_eq] at hmi
        by_contra hne
        have hnOw : ¬ O w := by
          intro hOw
          exact hne (@decide_eq_true _ (Classical.propDecidable _) hOw).symm
        apply hi
        dsimp only [bad]
        rw [ite_eq_right (by rwa [hwg]), cast_get]
        exact ⟨_, hmi⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, id_eq, decide_eq_true_eq] at hmi
        by_contra hne
        have hOw : O w := by
          by_contra hnOw
          exact hne (@decide_eq_false _ (Classical.propDecidable _) hnOw).symm
        apply hi
        dsimp only [bad]
        rw [ite_eq_left (by rwa [hwg]), cast_get]
        exact ⟨_, hmi⟩
  obtain ⟨R, hR, hall⟩ := hcov
  exact covering_low_sigma_two hR hall

end AMPerfect

section NonAdaptiveCompiler

/-- Compile a pair of generators `(G, H)` into a single non-adaptive oracle
machine that queries all words encoded in `G u = frameWords qs` and outputs
`H (u ++ qs.map A)` in time polynomial in `u.length`. -/
theorem nonadaptive_machine (G H : Generator) :
    ∃ (M : Machine) (rawTime : Polynomial Nat),
      ∀ (A : List Bool → Bool) (u : List Bool) (qs : List (List Bool)),
        G.generate u = frameWords qs →
        TracedReturns M A u (H.generate (u ++ qs.map A)) (rawTime.eval u.length) qs := by
  let gH := timedGenerator H
  let hi0 : (replyMachine G).base.Γ (replyMachine G).base.k₀ = Bool := G.inputBool
  let ho0 : (replyMachine G).base.Γ (replyMachine G).base.k₁ = Bool := rfl
  let M := BitOracleAppendInput.machine (replyMachine G) gH.tm hi0 ho0 H.inputBool gH.outputAlphabet
  let rawTime := replyTime G + gH.time.comp (X + generatorSize G) +
    C 4 * X + C 2 * generatorSize G + C 11
  refine ⟨M, rawTime, fun A u qs hqs => ?_⟩
  obtain ⟨batch, valid, listed⟩ := trace_replies G A
  have size : ∀ bits, (repliesWith A G bits).length ≤ (generatorSize G).eval bits.length :=
    fun bits => (frame_output_length A (G.generate bits)).trans
      (BitMachineCompose.output_length (timedGenerator G) bits)
  have complete := BitOracleAppendInput.polynomial_append_input_trace (replyMachine G) A
    (replyTime G) (generatorSize G) valid size hi0 ho0 rfl rfl gH H.inputBool rfl
  obtain ⟨c, tr, stop, out⟩ := complete u
  have hlog : batch u = qs := listed u qs (by rw [hqs, read_frame_words])
  have hval : H.generate (u ++ repliesWith A G u) = H.generate (u ++ qs.map A) := by
    rw [repliesWith, hqs, RawSATBatchOracleTM.frameOutput, read_frame_words]
  rw [hlog] at tr
  dsimp only at out
  rw [hval] at out
  exact ⟨c, tr, stop, out⟩

theorem writes_frameWords {X : Type} {s : X → List Bool} {k : X → Nat}
    (hk : Counts s k) (q : (a : X) → Fin (k a) → List Bool)
    (hq : Writes (rowInput s k) (fun z => q z.1 z.2)) :
    Writes s (fun a => frameWords (List.ofFn (q a))) := by
  have many := Writes.rows hk (fun a i => ThresholdEncoding.unary (q a i).length ++ q a i)
    (hq.length.unary.append hq)
  refine (hk.unary.append many).eq fun a => ?_
  rw [frameWords, List.length_ofFn, List.ofFn_eq_map, List.flatMap_map]

theorem shift_batch_to_sigma_two_oracle {O L : List Bool → Prop} {B : ShiftBatch}
    (clock : B.Clocked) (both : B.Both O L) : InSigmaTwoOracle O L := by
  obtain ⟨p, hp⟩ := unary_bound clock.1
  obtain ⟨q, hq⟩ := unary_bound clock.2.1
  let Dom := Σ w : List Bool, Transcript (p.eval w.length) × Transcript (q.eval w.length)
  let src (a : Dom) := beforeInput (beforeInput a.1 a.2.1) a.2.2
  obtain ⟨hwu, hv⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
    (r := fun a => List.ofFn a.2.2) (Writes.input src)
  obtain ⟨hw, hu⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2.1) hwu
  have hpx := prefix_writer (clock.1.pull _ hw) (fun a => hp a.1.length) (fun a => a.2.1) hu
  have hpy := prefix_writer (clock.2.1.pull _ hw) (fun a => hq a.1.length) (fun a => a.2.2) hv
  have hk := clock.2.2.1.pull _ hw
  let k (a : Dom) := B.count a.1.length
  let ask (a : Dom) (i : Fin (k a)) :=
    B.ask a.1 (padCoinPrefix (hp a.1.length) a.2.1) (padCoinPrefix (hq a.1.length) a.2.2) i
  have hask : Writes (rowInput src k) (fun z => ask z.1 z.2) :=
    clock.2.2.2.1.pull
      (fun z : Rows k => (⟨⟨z.1.1, padCoinPrefix (hp _) z.1.2.1, padCoinPrefix (hq _) z.1.2.2⟩, z.2⟩ : Rows B.num))
      ((Counts.column src k).unary.append ((hw.pair (hpx.pair hpy)).row k))
  obtain ⟨G, hG⟩ := writes_frameWords hk ask hask
  let postSrc (a : Σ d : Dom, Transcript (k d)) := src a.1 ++ List.ofFn a.2
  have hbase : Writes postSrc (fun z => src z.1) := by
    have hps := Writes.input postSrc
    obtain ⟨hw1, hr1⟩ := read_frame (s := postSrc) (w := fun z => beforeInput z.1.1 z.1.2.1)
      (r := fun z => List.ofFn z.1.2.2 ++ List.ofFn z.2)
      (hps.eq fun z => by simp [postSrc, src, beforeInput, frame, List.append_assoc])
    obtain ⟨hw0, _⟩ := read_frame (s := postSrc) (w := fun z => z.1.1)
      (r := fun z => List.ofFn z.1.2.1) hw1
    exact hw1.pair ((hr1.take (hw0.length.eval q)).eq fun z => List.take_left' List.length_ofFn)
  have hrep : Writes postSrc (fun z => List.ofFn z.2) :=
    ((Writes.input postSrc).drop hbase.length).eq fun z => List.drop_left
  have hw' := hw.pull Sigma.fst hbase
  obtain ⟨H, hH⟩ := clock.2.2.2.2.pull
    (fun z : Σ d : Dom, Transcript (k d) => (⟨z.1.1, true, z.2⟩ : B.Output))
    (hw'.pair ((Writes.fixed _ [true]).append hrep))
  obtain ⟨M, rawTime, hM⟩ := nonadaptive_machine G H
  let inLen : Polynomial Nat := 2 * (2 * X + 1 + p) + 1 + q
  refine ⟨M, p, q, rawTime.comp inLen, fun w => ?_⟩
  have hrun (u : Transcript (p.eval w.length)) (v : Transcript (q.eval w.length)) :
      Returns M (characteristic O) (beforeInput (beforeInput w u) v)
        [B.read w.length true (fun i => characteristic O (ask ⟨w, u, v⟩ i))]
        ((rawTime.comp inLen).eval w.length) := by
    have hr := returns_of_traced (hM (characteristic O) (src ⟨w, u, v⟩)
      (List.ofFn (ask ⟨w, u, v⟩)) (hG ⟨w, u, v⟩))
    have hlen : (src ⟨w, u, v⟩).length = inLen.eval w.length := by
      simp only [src, inLen, beforeInput, frame, List.length_append, ThresholdEncoding.unary_length,
        List.length_ofFn, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
      omega
    have hout : H.generate (src ⟨w, u, v⟩ ++ (List.ofFn (ask ⟨w, u, v⟩)).map (characteristic O)) =
        [B.read w.length true (fun i => characteristic O (ask ⟨w, u, v⟩ i))] := by
      rw [List.map_ofFn]
      exact hH ⟨⟨w, u, v⟩, fun i => characteristic O (ask ⟨w, u, v⟩ i)⟩
    rw [eval_comp, ← hlen, ← hout]
    exact hr
  refine ⟨fun u v => ⟨_, hrun u v⟩, ?_⟩
  have hLw : L w ↔ true = characteristic L w := by
    simp only [characteristic, eq_comm (a := true), @decide_eq_true_iff _ (Classical.propDecidable _)]
  rw [hLw, both w true]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := prefix_onto (hp w.length) x
    refine ⟨u, fun v => ?_⟩
    simpa only [ask, hx (padCoinPrefix (hq w.length) v)] using hrun u v
  · rintro ⟨u, hu⟩
    refine ⟨padCoinPrefix (hp w.length) u, fun y => ?_⟩
    obtain ⟨v, rfl⟩ := prefix_onto (hq w.length) y
    have eq := returns_unique (hrun u v) (hu v)
    simpa using eq

theorem ph_in_sigma_two_oracle_parity {L : List Bool → Prop} (hl : InPH L) :
    InSigmaTwoOracle parityLanguage L := by
  obtain ⟨_, clock, both⟩ := ShiftBatch.of_ph hl
  exact shift_batch_to_sigma_two_oracle clock both

theorem public_checkable_to_uniform {O : List Bool → Prop} (h : PublicCheckable O) :
    UniformCheckable O := by
  obtain ⟨C, clock, hC⟩ := h
  obtain ⟨c, hc⟩ := unary_bound clock.1
  let Dom := Σ w : List Bool, Transcript (c.eval w.length)
  let src (a : Dom) := beforeInput a.1 a.2
  obtain ⟨hw, hr⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2) (Writes.input src)
  have hpr := prefix_writer (clock.1.pull _ hw) (fun a => hc a.1.length) (fun a => a.2) hr
  have hk := clock.2.1.pull _ hw
  let k (a : Dom) := C.slots a.1.length
  let qList (a : Dom) (i : Fin (k a + 1)) : List Bool :=
    Fin.cases a.1 (fun j => C.ask a.1 (padCoinPrefix (hc a.1.length) a.2) j) i
  have hqList : Writes (rowInput src (fun a => k a + 1)) (fun z => qList z.1 z.2) := by
    have col := Counts.column src (fun a => k a + 1)
    refine Writes.decideCases (col.equal (Counts.constant _ 0)) ?_ ?_
    · exact ((hw.row _).reindex Subtype.val).eq fun z => by
        have : z.val.2 = 0 := Fin.ext (of_decide_eq_true (by simpa using z.property))
        simp [qList, this]
    · let prev (z : {x : Rows (fun a => k a + 1) // ¬ x.2.val = 0}) : Fin (k z.val.1) :=
        ⟨z.val.2.val - 1, by have h1 := z.val.2.isLt; dsimp only at h1; have h2 := z.property; omega⟩
      have hprev : Counts _ (fun z => (prev z).val) :=
        Counts.sub (col.reindex Subtype.val) (Counts.constant _ 1)
      have hcall := clock.2.2.1.pull
        (fun z : {x : Rows (fun a => k a + 1) // ¬ x.2.val = 0} =>
          (⟨⟨z.val.1.1, padCoinPrefix (hc _) z.val.1.2⟩, prev z⟩ : Rows C.count))
        (hprev.unary.append (((hw.pair hpr).row _).reindex Subtype.val))
      refine hcall.eq fun z => ?_
      have hne : z.val.2 ≠ 0 := fun e => z.property (congrArg Fin.val e)
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hne
      have hpj : prev z = j := Fin.ext (by simp [prev, ← hj])
      simp [qList, ← hj, hpj]
  obtain ⟨G, hG⟩ := writes_frameWords (hk.add (Counts.constant _ 1)) qList hqList
  let postSrc (a : Σ d : Dom, Transcript (k d + 1)) := src a.1 ++ List.ofFn a.2
  have hbase : Writes postSrc (fun z => src z.1) := by
    obtain ⟨hw0, hrest⟩ := read_frame (s := postSrc) (w := fun z => z.1.1)
      (r := fun z => List.ofFn z.1.2 ++ List.ofFn z.2)
      ((Writes.input postSrc).eq fun z => by simp [postSrc, src, beforeInput, frame, List.append_assoc])
    exact hw0.pair ((hrest.take (hw0.length.eval c)).eq fun z => List.take_left' List.length_ofFn)
  have hrep : Writes postSrc (fun z => List.ofFn z.2) :=
    ((Writes.input postSrc).drop hbase.length).eq fun z => List.drop_left
  have hw' := hw.pull Sigma.fst hbase
  have hpr' := hpr.pull Sigma.fst hbase
  have hclaim : Tests postSrc (fun z => z.2 0) :=
    Tests.digit hrep (fun _ => 0) (Counts.constant _ 0)
  have htail : Writes postSrc (fun z => List.ofFn (Fin.tail z.2)) :=
    (hrep.drop (Counts.constant _ 1)).eq fun z => by rw [List.ofFn_succ]; simp; rfl
  have hok : Tests postSrc (fun z =>
      C.post z.1.1 (padCoinPrefix (hc z.1.1.length) z.1.2) (z.2 0) (Fin.tail z.2)) :=
    clock.2.2.2.pull
      (fun z : Σ d : Dom, Transcript (k d + 1) =>
        (⟨⟨z.1.1, padCoinPrefix (hc _) z.1.2⟩, z.2 0, Fin.tail z.2⟩ : C.Reply))
      ((hw'.pair hpr').pair (hclaim.append htail))
  obtain ⟨H, hH⟩ := Writes.branch hok hclaim (Writes.fixed _ [])
  obtain ⟨M, rawTime, hM⟩ := nonadaptive_machine G H
  let inLen : Polynomial Nat := 2 * X + 1 + c
  have hrun (A : List Bool → Bool) (w : List Bool) (r : Transcript (c.eval w.length)) :
      Returns M A (beforeInput w r)
        (if C.run w A (padCoinPrefix (hc w.length) r) then some (A w) else none).toList
        ((rawTime.comp inLen).eval w.length) := by
    have hr0 := returns_of_traced (hM A (src ⟨w, r⟩) (List.ofFn (qList ⟨w, r⟩)) (hG ⟨w, r⟩))
    have hlen : (src ⟨w, r⟩).length = inLen.eval w.length := by
      simp only [src, inLen, beforeInput, frame, List.length_append, ThresholdEncoding.unary_length,
        List.length_ofFn, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]; omega
    have hout := hH ⟨⟨w, r⟩, fun i => A (qList ⟨w, r⟩ i)⟩
    rw [List.map_ofFn] at hr0
    have hcomp : A ∘ qList ⟨w, r⟩ = fun i => A (qList ⟨w, r⟩ i) := rfl
    have heq : H.generate (src ⟨w, r⟩ ++ List.ofFn (fun i => A (qList ⟨w, r⟩ i))) =
        (if C.run w A (padCoinPrefix (hc w.length) r) then some (A w) else none).toList := by
      refine hout.trans ?_
      dsimp only
      have hsame : C.post w (padCoinPrefix (hc w.length) r) (A (qList ⟨w, r⟩ 0))
          (Fin.tail fun i => A (qList ⟨w, r⟩ i)) = C.run w A (padCoinPrefix (hc w.length) r) := rfl
      rw [hsame]
      cases C.run w A (padCoinPrefix (hc w.length) r) <;> rfl
    rw [eval_comp, ← hlen]
    rwa [hcomp, heq] at hr0
  refine ⟨M, c, rawTime.comp inLen, fun A w r => ⟨_, hrun A w r⟩, ?_, ?_⟩
  · intro w
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hnr => ?_)).trans
      (RandomQuery.prefix_bound (hc w.length) (fun t => C.run w (characteristic O) t = false) 3 (hC.1 w))
    by_contra hne
    have htr := Bool.eq_true_of_not_eq_false hne
    have hr := hrun (characteristic O) w r
    rw [htr] at hr
    exact hnr hr
  · intro A w
    by_cases hAw : A w = characteristic O w
    · have hempty : (fun r : Transcript (c.eval w.length) =>
          Returns M A (beforeInput w r) [!characteristic O w] ((rawTime.comp inLen).eval w.length)) =
          fun _ => False := by
        funext r
        apply propext
        refine iff_false_intro fun hbad => ?_
        have eq := returns_unique hbad (hrun A w r)
        cases e : C.run w A (padCoinPrefix (hc w.length) r)
        · simp [e] at eq
        · simp [e, hAw] at eq
      rw [hempty]; simp [eventCount]
    · refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hbad => ?_)).trans
        (RandomQuery.prefix_bound (hc w.length) (fun t => C.run w A t = true) 3 (hC.2 A w hAw))
      have eq := returns_unique hbad (hrun A w r)
      cases e : C.run w A (padCoinPrefix (hc w.length) r)
      · simp [e] at eq
      · rfl

attribute [local irreducible] RawParityWitnessVerifierTM.parityCircuit
  RawParityWitnessVerifierTM.parityGateCircuit RawParityWitnessVerifierTM.parityConstraints
  RawParityWitnessVerifierTM.parityTailWidth LocalArithmetization.degreeBound
  UniformCheck.coins UniformCheck.slots in
theorem parity_public_checkable : PublicCheckable parityLanguage := by
  let C : PublicChecker :=
    { coins := UniformCheck.coins
      slots := UniformCheck.slots
      ask := UniformCheck.query
      post := UniformCheck.post }
  have hchar (w : List Bool) : characteristic parityLanguage w = BinaryResidue.wordCircuitParity w :=
    Bool.eq_iff_iff.mpr (@decide_eq_true_iff (parityLanguage w) (Classical.propDecidable _))
  refine ⟨C, UniformCheck.timed, ?_, ?_⟩
  · intro w
    have hnone : ∀ r, C.run w (characteristic parityLanguage) r = true := fun r =>
      UniformCheck.complete w (characteristic parityLanguage) hchar r
    have hempty : (fun r => C.run w (characteristic parityLanguage) r = false) = fun _ => False :=
      funext fun r => propext (iff_false_intro (by rw [hnone r]; decide))
    rw [hempty]; simp [eventCount]
  · intro A w hAw
    rw [hchar] at hAw
    have h4 : 4 * eventCount (Transcript (C.coins w.length)) (fun r => C.run w A r = true) ≤
        Fintype.card (Transcript (C.coins w.length)) := UniformCheck.wrong_count w A hAw
    exact (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)).trans h4

theorem parity_uniform_checkable : UniformCheckable parityLanguage :=
  public_checkable_to_uniform parity_public_checkable

end NonAdaptiveCompiler

end NPOracle.H2Lowness
