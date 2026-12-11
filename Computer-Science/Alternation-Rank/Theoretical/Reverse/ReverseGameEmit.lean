import Theoretical.Reverse.ReverseGameParse
import Theoretical.Machines.BitOracle.BitWriterState
import Theoretical.Machines.BitOracle.BitPredicates
import Theoretical.Machines.BitOracle.BitDigits
import Theoretical.Machines.BitOracle.BitBlockRows
import Theoretical.Machines.BitOracle.BitMachineClean
import Theoretical.Machines.BitOracle.BitMachineCompose
import Theoretical.Machines.Circuits.RawCircuitTM
import Theoretical.Machines.SAT.RawSATBatchTimedReply
import Theoretical.Rank.KrentelClassModel
import Paper.ScoreCompare
import Paper.NegativeSharp

namespace NPOracle.ReverseGame

open Turing StateTransition Polynomial ThresholdEncoding ActualRankEncoding
  SATQueryCertificate BitEmit TodaExistential.Timed ProjectionBucket

/-! ### Converting between `TM2ComputableInPolyTime` and `SATQueryCertificate.Generator` -/

theorem gen_of_tm2 {f : List Bool → List Bool} (F : TM2ComputableInPolyTime id id f) :
    Computes f := by
  obtain ⟨IdG, hId⟩ := BitEmit.self
  let h1 := BitMachineCompose.polynomialComposition (RawSATBatch.timedGenerator IdG) F
  let h2 := BitMachineCompose.polynomialComposition h1 (RawSATBatch.timedGenerator IdG)
  have hIn : h2.tm.Γ h2.tm.k₀ = Bool := IdG.inputBool
  have hOut : h2.tm.Γ h2.tm.k₁ = Bool := IdG.outputBool
  refine ⟨⟨h2.tm, hIn, hOut, f, h2.time, fun w => ?_⟩, rfl⟩
  have hr := h2.outputsFun w
  have hcast : ∀ {α : Type} (e : α = Bool) (l : List Bool),
      l.map (Equiv.cast e).invFun = cast (congrArg List e.symm) l := by
    intro α e l; cases e; simp
  have hi : w.map h2.inputAlphabet.invFun = cast (congrArg List hIn.symm) w := hcast IdG.inputBool w
  have ho : (f w).map h2.outputAlphabet.invFun = cast (congrArg List hOut.symm) (f w) := hcast IdG.outputBool (f w)
  have hfw : IdG.generate (f (IdG.generate w)) = f w := by rw [hId]; rfl
  change TM2OutputsInTime h2.tm (w.map h2.inputAlphabet.invFun)
    (some ((IdG.generate (f (IdG.generate w))).map h2.outputAlphabet.invFun)) (h2.time.eval w.length) at hr
  rw [hi, hfw, ho] at hr
  exact ⟨hr⟩

theorem tm2_of_gen (G : Generator) : Nonempty (TM2ComputableInPolyTime id id G.generate) :=
  ⟨RawSATBatch.timedGenerator G⟩

theorem tm2_of_computes {f : List Bool → List Bool} (h : Computes f) :
    Nonempty (TM2ComputableInPolyTime id id f) := by
  obtain ⟨G, rfl⟩ := h
  exact tm2_of_gen G

/-! ### `Krentel.MetricReduction` basic combinators -/

theorem metricReduction_refl (f : List Bool → List Bool) : Krentel.MetricReduction f f := by
  obtain ⟨pre, hpre⟩ := BitEmit.self
  have hw := (read_frame (s := fun p : List Bool × List Bool => frame p.1 p.2)
    (w := Prod.fst) (r := Prod.snd) (Writes.input _)).2
  obtain ⟨post, hpost⟩ := hw
  exact ⟨pre, post, fun w => by rw [hpost (w, f (pre.generate w)), hpre]; rfl⟩

theorem metricReduction_trans {f g h : List Bool → List Bool}
    (hfg : Krentel.MetricReduction f g) (hgh : Krentel.MetricReduction g h) :
    Krentel.MetricReduction f h := by
  obtain ⟨pre₁, post₁, eq₁⟩ := hfg
  obtain ⟨pre₂, post₂, eq₂⟩ := hgh
  obtain ⟨pre, hpre⟩ := BitEmit.compose ⟨pre₁, rfl⟩ ⟨pre₂, rfl⟩
  let S := fun p : List Bool × List Bool => frame p.1 p.2
  obtain ⟨hw, hv⟩ := read_frame (s := S) (w := Prod.fst) (r := Prod.snd) (Writes.input S)
  have hmid : Writes S (fun p => pre₁.generate p.1) := hw.map ⟨pre₁, rfl⟩
  have hgval : Writes S (fun p => post₂.generate (frame (pre₁.generate p.1) p.2)) :=
    (hmid.pair hv).map ⟨post₂, rfl⟩
  obtain ⟨post, hpost⟩ := (hw.pair hgval).map ⟨post₁, rfl⟩
  refine ⟨pre, post, fun w => ?_⟩
  rw [hpre, hpost (w, h (pre₂.generate (pre₁.generate w)))]
  dsimp only; rw [← eq₂, ← eq₁]

theorem metricReduction_of_writes {f g : List Bool → List Bool}
    {preF : List Bool → List Bool} {postF : List Bool × List Bool → List Bool}
    (hpre : Computes preF)
    (hpost : Writes (fun p : List Bool × List Bool => frame p.1 p.2) postF)
    (heq : ∀ w, f w = postF (w, g (preF w))) : Krentel.MetricReduction f g := by
  obtain ⟨pre, rfl⟩ := hpre
  obtain ⟨post, hp⟩ := hpost
  exact ⟨pre, post, fun w => (heq w).trans (hp _).symm⟩

/-! ### Unary, frame, and big-endian `BitEmit` writers -/

end NPOracle.ReverseGame

namespace NPOracle.BitEmit

open ThresholdEncoding ActualRankEncoding SATQueryCertificate TodaExistential.Timed
  ProjectionBucket ReverseGame

section Writers

variable {A : Type} {s : A → List Bool}

theorem Tests.beq' {p q : A → Bool} (hp : Tests s p) (hq : Tests s q) :
    Tests s (fun a => p a == q a) :=
  (hp.xor hq).not.same fun a => by cases p a <;> cases q a <;> rfl

theorem Counts.ite {p : A → Bool} {m n : A → Nat} (hp : Tests s p)
    (hm : Counts s m) (hn : Counts s n) : Counts s (fun a => if p a then m a else n a) :=
  (Writes.branch hp hm hn).eq fun a => by cases h : p a <;> simp [h]

theorem Counts.max {m n : A → Nat} (hm : Counts s m) (hn : Counts s n) : Counts s (fun a => max (m a) (n a)) :=
  (Counts.ite (hm.le hn) hn hm).same fun a => by by_cases h : m a ≤ n a <;> simp [h, Nat.max_def]

theorem Writes.cons {b : A → Bool} {w : A → List Bool} (hb : Tests s b) (hw : Writes s w) :
    Writes s (fun a => b a :: w a) :=
  hb.append hw

theorem Writes.tail {w : A → List Bool} (hw : Writes s w) : Writes s (fun a => (w a).tail) :=
  (hw.drop (Counts.constant s 1)).eq fun a => by cases w a <;> rfl

theorem Writes.tableFn {k : A → Nat} (hk : Counts s k) (f : ∀ a, Fin (k a) → List Bool)
    (hf : Writes (rowInput s k) (fun z => f z.1 z.2)) :
    Writes s (fun a => BitEmit.table (List.ofFn (f a))) := by
  refine (Writes.rows hk (fun a i => frame (f a i) []) (hf.pair (Writes.fixed _ []))).eq fun a => ?_
  simp [BitEmit.table, List.ofFn_eq_map, List.flatMap_map]

private theorem indexOnes_all_true (k : Nat) :
    BitEmit.indexOnes.apply false (List.replicate k true) = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons true) ih

private theorem readUnary_none_iff (w : List Bool) :
    readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
    cases b with
    | false => simp [readUnary, List.replicate_succ]
    | true =>
      cases hu : readUnary w with
      | none =>
        have hw := ih.mp hu
        simp only [readUnary, hu, Option.map_none, List.length_cons, List.replicate_succ, true_iff]
        exact congrArg (List.cons true) hw
      | some _ =>
        simp only [readUnary, hu, Option.map_some, reduceCtorEq, false_iff]
        intro h
        have hw : w = List.replicate w.length true := by
          simpa [List.replicate_succ] using h
        rw [ih.mpr hw] at hu; cases hu

theorem Writes.readUnary_ok {w : A → List Bool} (hw : Writes s w) :
    Tests s (fun a => (readUnary (w a)).isSome) := by
  refine (hw.ones.lt hw.length).same fun a => ?_
  cases hu : readUnary (w a) with
  | none =>
    have hall := (readUnary_none_iff (w a)).mp hu
    have h1 : (indexOnes.apply false (w a)).length = (w a).length := by
      conv_lhs => rw [hall]
      rw [indexOnes_all_true, List.length_replicate]
    simp [h1]
  | some p =>
    have h := readUnary_eq_append hu
    have h1 : (indexOnes.apply false (w a)).length = p.1 := by
      conv_lhs => rw [h]
      rw [first_ones, List.length_replicate]
    have h2 : (w a).length = p.1 + 1 + p.2.length := by rw [h]; simp [unary_length]
    simp [h1, h2]; omega

theorem Writes.readUnary_val {w : A → List Bool} (hw : Writes s w) :
    Counts s (fun a => ((readUnary (w a)).map Prod.fst).getD 0) := by
  refine (Counts.ite hw.readUnary_ok hw.ones (Counts.constant s 0)).same fun a => ?_
  cases hu : readUnary (w a) with
  | none => simp
  | some p =>
    simp [readUnary_eq_append hu, first_ones]

theorem Writes.readUnary_rest {w : A → List Bool} (hw : Writes s w) :
    Writes s (fun a => ((readUnary (w a)).map Prod.snd).getD []) := by
  refine (Writes.branch hw.readUnary_ok (hw.map (stream BitStream.untag false)) (Writes.fixed s [])).eq fun a => ?_
  cases hu : readUnary (w a) with
  | none => simp
  | some p =>
    simp [readUnary_eq_append hu, drop_index]

theorem Writes.readFrame_parts {w : A → List Bool} (hw : Writes s w) :
    Tests s (fun a => (readFrame (w a)).isSome) ∧
    Writes s (fun a => ((readFrame (w a)).map Prod.fst).getD []) ∧
    Writes s (fun a => ((readFrame (w a)).map Prod.snd).getD []) := by
  have hu := hw.readUnary_ok
  have hlen := hw.readUnary_val
  have hrest := hw.readUnary_rest
  have hok : Tests s (fun a => (readFrame (w a)).isSome) := by
    refine (hu.and (hlen.le hrest.length)).same fun a => ?_
    unfold readFrame
    cases h : readUnary (w a) with
    | none => simp
    | some p => by_cases hl : p.1 ≤ p.2.length <;> simp [hl]
  refine ⟨hok, ?_, ?_⟩
  · refine (Writes.branch hok (hrest.take hlen) (Writes.fixed s [])).eq fun a => ?_
    unfold readFrame
    cases h : readUnary (w a) with
    | none => simp
    | some p => by_cases hl : p.1 ≤ p.2.length <;> simp [hl]
  · refine (Writes.branch hok (hrest.drop hlen) (Writes.fixed s [])).eq fun a => ?_
    unfold readFrame
    cases h : readUnary (w a) with
    | none => simp
    | some p => by_cases hl : p.1 ≤ p.2.length <;> simp [hl]

theorem Writes.readFrameList_parts {k : A → Nat} {w : A → List Bool}
    (hk : Counts s k) (hw : Writes s w) :
    Tests s (fun a => (readFrameList (k a) (w a)).isSome) ∧
    Writes s (fun a => ((readFrameList (k a) (w a)).map fun p => BitEmit.table p.1).getD []) ∧
    Writes s (fun a => ((readFrameList (k a) (w a)).map Prod.snd).getD []) := by
  let st : A → Nat → List Bool := fun a i =>
    match readFrameList i (w a) with
    | none => [false]
    | some (xs, suf) => true :: frame (BitEmit.table xs) suf
  have hstart : Writes s (fun a => st a 0) :=
    (Tests.fixed s true).cons ((Writes.fixed s []).pair hw)
  have hstep : ∀ (u : Rows k → List Bool), Writes u (fun z => s z.1) →
      Counts u (fun z => z.2.val) → Writes u (fun z => st z.1 z.2.val) →
      Writes u (fun z => st z.1 (z.2.val + 1)) := by
    intro u _ _ hold
    have hok := hold.head
    obtain ⟨_, hacc, hsuf⟩ := hold.tail.readFrame_parts
    obtain ⟨hfr, hhd, htl⟩ := hsuf.readFrame_parts
    have hnew := (Tests.fixed u true).cons ((hacc.append (hhd.pair (Writes.fixed u []))).pair htl)
    refine (Writes.branch (hok.and hfr) hnew (Writes.fixed u [false])).eq fun z => ?_
    have happend : ∀ (i : Nat) (xs : List Bool),
        readFrameList (i + 1) xs =
          (do let (ys, mid) ← readFrameList i xs; let (last, suf) ← readFrame mid; some (ys ++ [last], suf)) := by
      intro i
      induction i with
      | zero => intro xs; cases readFrame xs <;> rfl
      | succ i ih =>
        intro xs
        cases hrx : readFrame xs with
        | none =>
          simp only [readFrameList, hrx, bind, Option.bind_none]
        | some p =>
          rw [show readFrameList (i + 1 + 1) xs =
              (readFrameList (i + 1) p.2).bind (fun r => some (p.1 :: r.1, r.2)) from by
            simp only [readFrameList, hrx, bind, Option.bind_some]]
          rw [show readFrameList (i + 1) xs =
              (readFrameList i p.2).bind (fun r => some (p.1 :: r.1, r.2)) from by
            simp only [readFrameList, hrx, bind, Option.bind_some]]
          rw [ih p.2]
          cases readFrameList i p.2 with
          | none => rfl
          | some q =>
            simp only [bind, Option.bind_some]
            cases readFrame q.2 <;> rfl
    change (if _ then _ else _) = match readFrameList (z.2.val + 1) (w z.1) with
      | none => [false]
      | some (xs, suf) => true :: frame (BitEmit.table xs) suf
    rw [happend z.2.val (w z.1)]
    cases hr : readFrameList z.2.val (w z.1) with
    | none => simp [st, hr]
    | some p =>
      simp only [st, hr, List.headD_cons, List.tail_cons, readFrame_encode, Option.map_some,
        Option.getD_some, bind, Option.bind_some, Bool.true_and]
      cases hf : readFrame p.2 with
      | none => simp
      | some q => simp [BitEmit.table, List.flatMap_append]
  have hbound : ∀ a i, i ≤ k a → (st a i).length ≤ (w a).length + (w a).length + 2 := by
    have hlen : ∀ (i : Nat) (bs : List Bool) (xs : List (List Bool)) (suf : List Bool),
        readFrameList i bs = some (xs, suf) → bs = BitEmit.table xs ++ suf := by
      intro i
      induction i with
      | zero => intro bs xs suf h; cases h; rfl
      | succ i ih =>
        intro bs xs suf h
        unfold readFrameList at h
        cases hf : readFrame bs with
        | none => simp [hf] at h
        | some p =>
          cases ht : readFrameList i p.2 with
          | none => simp [hf, ht] at h
          | some q =>
            simp only [hf, ht, bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [readFrame_eq_some hf, ih _ _ _ ht]
            simp [BitEmit.table, frame, List.append_assoc]
    intro a i _
    dsimp only [st]
    cases hr : readFrameList i (w a) with
    | none => simp
    | some p =>
      have heq := congrArg List.length (hlen i (w a) p.1 p.2 hr)
      simp only [List.length_append] at heq
      simp only [List.length_cons, frame, List.length_append, unary_length]; omega
  have hfin := Writes.boundedSteps hk ((hw.length.add hw.length).add (Counts.constant s 2)) st hstart hstep hbound
  have hok : Tests s (fun a => (readFrameList (k a) (w a)).isSome) := by
    refine hfin.head.same fun a => ?_
    dsimp only [st]; cases readFrameList (k a) (w a) <;> rfl
  obtain ⟨_, hacc, hsuf⟩ := hfin.tail.readFrame_parts
  refine ⟨hok, ?_, ?_⟩
  · refine (Writes.branch hok hacc (Writes.fixed s [])).eq fun a => ?_
    dsimp only [st]; cases readFrameList (k a) (w a) <;> simp
  · refine (Writes.branch hok hsuf (Writes.fixed s [])).eq fun a => ?_
    dsimp only [st]; cases readFrameList (k a) (w a) <;> simp

theorem Computes.stripLeadingFalse : Computes stripLeadingFalse :=
  stream stripLeadingFalseTable false

theorem Writes.stripLeadingFalse {w : A → List Bool} (hw : Writes s w) :
    Writes s (fun a => ReverseGame.stripLeadingFalse (w a)) :=
  hw.map Computes.stripLeadingFalse

theorem Writes.shiftRightBits {w : A → List Bool} {k : A → Nat}
    (hw : Writes s w) (hk : Counts s k) :
    Writes s (fun a => ReverseGame.shiftRightBits (w a) (k a)) :=
  hw.take (hw.length.sub hk)

theorem Writes.testBitBigEndian {w : A → List Bool} {j : A → Nat}
    (hw : Writes s w) (hj : Counts s j) :
    Tests s (fun a => ReverseGame.testBitBigEndian (w a) (j a)) :=
  (Writes.branch (hj.lt hw.length)
    (hw.bit ((hw.length.sub (Counts.constant s 1)).sub hj))
    (Tests.fixed s false)).eq fun a => by
    unfold ReverseGame.testBitBigEndian; split <;> simp_all

theorem Writes.encodeNat_of_counts {m : A → Nat} (hm : Counts s m) :
    Writes s (fun a => encodeNat (m a)) := by
  have hlb := lowBits_of_counts hm hm
  refine (hlb.map BitEmit.reverse).stripLeadingFalse.eq fun a => ?_
  have hrev : (lowBits (m a) (m a)).reverse = bigEndian (m a) (m a) := by
    rw [← NegativeSharp.bits, List.reverse_reverse]; rfl
  rw [hrev, stripLeadingFalse_bigEndian Nat.lt_two_pow_self]

theorem Writes.encodeNat_of_lowBits {n m : A → Nat}
    (h : Writes s (fun a => lowBits (n a) (m a))) (hm : ∀ a, m a < 2 ^ n a) :
    Writes s (fun a => encodeNat (m a)) := by
  refine (h.map BitEmit.reverse).stripLeadingFalse.eq fun a => ?_
  have hrev : (lowBits (n a) (m a)).reverse = bigEndian (n a) (m a) := by
    rw [← NegativeSharp.bits, List.reverse_reverse]; rfl
  rw [hrev, stripLeadingFalse_bigEndian (hm a)]

theorem Writes.lowBits_of_bigEndian {w : A → List Bool} (hw : Writes s w) :
    Writes s (fun a => lowBits (w a).length (readNat (w a))) := by
  refine (hw.map BitEmit.reverse).eq fun a => ?_
  rw [← NegativeSharp.bits]
  congr 1; unfold readNat; rw [encode_binaryValue, List.ofFn_get]

theorem Writes.encodeNat_of_bigEndian {w : A → List Bool} (hw : Writes s w) :
    Writes s (fun a => encodeNat (readNat (w a))) :=
  hw.stripLeadingFalse.eq fun a => stripLeadingFalse_readNat (w a)

/-- Binary subtraction `a - b` in width `n` (assuming `b ≤ a < 2^n`). -/
theorem Writes.lowBits_sub {n a b : A → Nat}
    (hn : Counts s n)
    (ha : Writes s (fun x => lowBits (n x) (a x)))
    (hb : Writes s (fun x => lowBits (n x) (b x)))
    (hle : ∀ x, b x ≤ a x) (hfit : ∀ x, a x < 2 ^ n x) :
    Writes s (fun x => lowBits (n x) (a x - b x)) := by
  have inv : Writes s (fun x => lowBits (n x) (2 ^ n x - (b x + 1))) := by
    unfold lowBits
    apply Writes.digits hn
    have bit := low_digit (hb.row n) (fun z => z.2) (Counts.column s n)
    exact bit.not.same fun z =>
      (Nat.testBit_two_pow_sub_succ ((hle z.1).trans_lt (hfit z.1)) z.2.val).symm |> fun h => by
        simpa [z.2.isLt] using h
  have one : Writes s (fun x => lowBits (n x) 1) := by
    have w := two_pow_writer hn (Counts.constant s 0)
    exact w.eq fun x => by simp
  have negB := sum_writer hn inv one
  have res := sum_writer hn ha negB
  refine res.eq fun x => ?_
  unfold lowBits; congr 1; funext i
  have hmod : (a x + (2 ^ n x - (b x + 1) + 1)) % 2 ^ n x = (a x - b x) % 2 ^ n x := by
    have h1 := hle x; have h2 := hfit x
    rw [show a x + (2 ^ n x - (b x + 1) + 1) = (a x - b x) + 1 * 2 ^ n x by omega,
      Nat.add_mul_mod_self_right]
  have h1 := Nat.testBit_mod_two_pow (a x + (2 ^ n x - (b x + 1) + 1)) (n x) i.val
  have h2 := Nat.testBit_mod_two_pow (a x - b x) (n x) i.val
  simp only [i.isLt, decide_true, Bool.true_and] at h1 h2
  rw [← h1, hmod, h2]

/-- Wait: keep `encodeNat_double`, `encodeNat_pred`, `encodeNat_add_const`, `lowBits_sub` clean. -/
theorem Writes.lowBits_sub_clean {n a b : A → Nat}
    (hn : Counts s n)
    (ha : Writes s (fun x => lowBits (n x) (a x)))
    (hb : Writes s (fun x => lowBits (n x) (b x)))
    (hle : ∀ x, b x ≤ a x) (hfit : ∀ x, a x < 2 ^ n x) :
    Writes s (fun x => lowBits (n x) (a x - b x)) := by
  exact Writes.lowBits_sub hn ha hb hle hfit

/-! ### `encodeFormula` writers -/

theorem Writes.formulaLiteral (b : A → Bool) (hb : Tests s b) :
    Writes s (fun a => encodeFormula (n := 0) (.literal (b a))) :=
  (Writes.fixed s [false, false]).append hb

theorem Writes.formulaLiteral' {n : A → Nat} (b : A → Bool) (hb : Tests s b) :
    Writes s (fun a => encodeFormula (n := n a) (.literal (b a))) :=
  (Writes.fixed s [false, false]).append hb

theorem Writes.formulaInput {n : A → Nat} (w : ∀ a, Fin (n a)) (hw : Counts s (fun a => (w a).val)) :
    Writes s (fun a => encodeFormula (.input (w a))) :=
  (Writes.fixed s [false, true, false]).append hw.unary

theorem Writes.formulaNeg {n : A → Nat} {p : ∀ a, UnboundedFormula (Fin (n a))}
    (hp : Writes s (fun a => encodeFormula (p a))) :
    Writes s (fun a => encodeFormula (.neg (p a))) :=
  (Writes.fixed s [false, true, true]).append hp

theorem Writes.formulaAll {n k : A → Nat} (hk : Counts s k)
    (args : ∀ a, Fin (k a) → UnboundedFormula (Fin (n a)))
    (hargs : Writes (rowInput s k) (fun z => encodeFormula (args z.1 z.2))) :
    Writes s (fun a => encodeFormula (.all (args a))) :=
  ((Writes.fixed s [true, false, false]).append hk.unary).append
    (Writes.rows hk (fun a i => encodeFormula (args a i)) hargs)

theorem Writes.formulaAny {n k : A → Nat} (hk : Counts s k)
    (args : ∀ a, Fin (k a) → UnboundedFormula (Fin (n a)))
    (hargs : Writes (rowInput s k) (fun z => encodeFormula (args z.1 z.2))) :
    Writes s (fun a => encodeFormula (.any (args a))) :=
  ((Writes.fixed s [true, false, true]).append hk.unary).append
    (Writes.rows hk (fun a i => encodeFormula (args a i)) hargs)

theorem Writes.formulaBoth {n : A → Nat} {p q : ∀ a, UnboundedFormula (Fin (n a))}
    (hp : Writes s (fun a => encodeFormula (p a)))
    (hq : Writes s (fun a => encodeFormula (q a))) :
    Writes s (fun a => encodeFormula (.both (p a) (q a))) := by
  refine ((Writes.fixed s ([true, false, false] ++ unary 2)).append (hp.append hq)).eq fun a => ?_
  simp [UnboundedFormula.both, encodeFormula, show List.finRange 2 = [0, 1] from rfl]

theorem Writes.formulaEither {n : A → Nat} {p q : ∀ a, UnboundedFormula (Fin (n a))}
    (hp : Writes s (fun a => encodeFormula (p a)))
    (hq : Writes s (fun a => encodeFormula (q a))) :
    Writes s (fun a => encodeFormula (.either (p a) (q a))) := by
  refine ((Writes.fixed s ([true, false, true] ++ unary 2)).append (hp.append hq)).eq fun a => ?_
  simp [UnboundedFormula.either, encodeFormula, show List.finRange 2 = [0, 1] from rfl]

theorem Writes.formulaImplies {n : A → Nat} {p q : ∀ a, UnboundedFormula (Fin (n a))}
    (hp : Writes s (fun a => encodeFormula (p a)))
    (hq : Writes s (fun a => encodeFormula (q a))) :
    Writes s (fun a => encodeFormula (ReverseGame.formulaImplies (p a) (q a))) :=
  Writes.formulaEither (Writes.formulaNeg hp) hq

theorem Writes.formulaAgree {n : A → Nat} {p q : ∀ a, UnboundedFormula (Fin (n a))}
    (hp : Writes s (fun a => encodeFormula (p a)))
    (hq : Writes s (fun a => encodeFormula (q a))) :
    Writes s (fun a => encodeFormula (.agree (p a) (q a))) :=
  Writes.formulaEither (Writes.formulaBoth hp hq) (Writes.formulaBoth (Writes.formulaNeg hp) (Writes.formulaNeg hq))

theorem Writes.formulaXor {n : A → Nat} {p q : ∀ a, UnboundedFormula (Fin (n a))}
    (hp : Writes s (fun a => encodeFormula (p a)))
    (hq : Writes s (fun a => encodeFormula (q a))) :
    Writes s (fun a => encodeFormula (.xor (p a) (q a))) :=
  Writes.formulaEither (Writes.formulaBoth (Writes.formulaNeg hp) hq) (Writes.formulaBoth hp (Writes.formulaNeg hq))

theorem Writes.formulaSelect {n : A → Nat} {c p q : ∀ a, UnboundedFormula (Fin (n a))}
    (hc : Writes s (fun a => encodeFormula (c a)))
    (hp : Writes s (fun a => encodeFormula (p a)))
    (hq : Writes s (fun a => encodeFormula (q a))) :
    Writes s (fun a => encodeFormula (.select (c a) (p a) (q a))) :=
  Writes.formulaEither (Writes.formulaBoth hc hp) (Writes.formulaBoth (Writes.formulaNeg hc) hq)

theorem Writes.formulaWordEq {n k : A → Nat} (hk : Counts s k)
    (a b : ∀ x, Fin (k x) → UnboundedFormula (Fin (n x)))
    (ha : Writes (rowInput s k) (fun z => encodeFormula (a z.1 z.2)))
    (hb : Writes (rowInput s k) (fun z => encodeFormula (b z.1 z.2))) :
    Writes s (fun x => encodeFormula (ReverseGame.formulaWordEq (a x) (b x))) :=
  Writes.formulaAll hk _ (Writes.formulaAgree ha hb)

theorem Writes.formulaWordLt {n k : A → Nat} (hk : Counts s k)
    (a b : ∀ x, Fin (k x) → UnboundedFormula (Fin (n x)))
    (ha : Writes (rowInput s k) (fun z => encodeFormula (a z.1 z.2)))
    (hb : Writes (rowInput s k) (fun z => encodeFormula (b z.1 z.2))) :
    Writes s (fun x => encodeFormula (ReverseGame.formulaWordLt (a x) (b x))) := by
  apply Writes.formulaAny hk
  apply Writes.formulaBoth (Writes.formulaBoth (Writes.formulaNeg ha) hb)
  apply Writes.formulaAll (hk.row k)
  let src := (Writes.input s).row k |>.row (fun z => k z.1)
  have hj := Counts.column (rowInput s k) (fun z => k z.1)
  have hi := (Counts.column s k).row (fun z => k z.1)
  have hkey : Writes (rowInput (rowInput s k) (fun z => k z.1))
      (fun z => rowInput s k ⟨z.1.1, z.2⟩) := hj.unary.append src
  have haj := ha.pull (fun (z : Rows (fun y : Rows k => k y.1)) => (⟨z.1.1, z.2⟩ : Rows k)) hkey
  have hbj := hb.pull (fun (z : Rows (fun y : Rows k => k y.1)) => (⟨z.1.1, z.2⟩ : Rows k)) hkey
  have htest := hj.lt hi
  have hbr := Writes.branch htest (Writes.formulaAgree haj hbj)
    (Writes.formulaLiteral' (n := fun z => n z.1.1) (fun _ => true) (Tests.fixed _ true))
  exact hbr.eq fun (z : Rows (fun y : Rows k => k y.1)) => by
    by_cases h : z.2 < z.1.2 <;> simp [h]

/-! ### `remapStream` writer -/

private theorem remapStreamAux_bound (f : Nat → Nat) (M : Nat) :
    ∀ (t : Nat) (rem out : List Bool),
    (∀ v, v < rem.length → f v ≤ M) →
    (remapStreamAux f t (rem, out)).1.length + (remapStreamAux f t (rem, out)).2.length ≤
      out.length + rem.length * (M + 2)
  | 0, rem, out, _ => by
    have : rem.length ≤ rem.length * (M + 2) := Nat.le_mul_of_pos_right _ (by omega)
    dsimp [remapStreamAux]; omega
  | t + 1, rem, out, hrem => by
    simp only [remapStreamAux]
    have hnil : ∀ xs : List Bool, remapStep f xs out = ([], out) →
        (remapStreamAux f t (remapStep f xs out)).1.length +
        (remapStreamAux f t (remapStep f xs out)).2.length ≤ out.length + xs.length * (M + 2) := by
      intro xs hxs; rw [hxs]
      have ih := remapStreamAux_bound f M t [] out (fun v hv => by simp at hv)
      simp at ih; nlinarith
    rcases rem with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, rest⟩⟩⟩
    · exact hnil _ rfl
    · exact hnil _ rfl
    · exact hnil _ rfl
    · have ih := remapStreamAux_bound f M t rest (out ++ [false, false, c])
        (fun v hv => hrem v (by simp; omega))
      simp [remapStep] at ih ⊢; nlinarith
    · exact hnil _ rfl
    · cases c with
      | false =>
        have hs : remapStep f (false :: true :: false :: rest) out =
            match readUnary rest with
            | some (v, tail) => (tail, out ++ [false, true, false] ++ unary (f v))
            | none => ([], out) := rfl
        rw [hs]
        cases hu : readUnary rest with
        | none =>
          have ih := remapStreamAux_bound f M t [] out (fun v hv => by simp at hv)
          simp at ih ⊢; nlinarith
        | some q =>
          have hru := readUnary_eq_append hu
          have hfv : f q.1 ≤ M := hrem q.1 (by rw [hru]; simp [unary_length]; omega)
          have hlen : rest.length = q.1 + 1 + q.2.length := by rw [hru]; simp [unary_length]
          have ih := remapStreamAux_bound f M t q.2 (out ++ [false, true, false] ++ unary (f q.1))
            (fun v hv => hrem v (by simp; omega))
          simp [unary_length] at ih ⊢; nlinarith
      | true =>
        have ih := remapStreamAux_bound f M t rest (out ++ [false, true, true])
          (fun v hv => hrem v (by simp; omega))
        simp [remapStep] at ih ⊢; nlinarith
    · exact hnil _ rfl
    · exact hnil _ rfl
    · have hs : remapStep f (true :: false :: c :: rest) out =
          match readUnary rest with
          | some (k, tail) => (tail, out ++ [true, false, c] ++ unary k)
          | none => ([], out) := rfl
      rw [hs]
      cases hu : readUnary rest with
      | none =>
        have ih := remapStreamAux_bound f M t [] out (fun v hv => by simp at hv)
        simp at ih ⊢; nlinarith
      | some q =>
        have hru := readUnary_eq_append hu
        have hlen : rest.length = q.1 + 1 + q.2.length := by rw [hru]; simp [unary_length]
        have ih := remapStreamAux_bound f M t q.2 (out ++ [true, false, c] ++ unary q.1)
          (fun v hv => hrem v (by simp; omega))
        simp [unary_length] at ih ⊢; nlinarith
    · exact hnil _ rfl
    · exact hnil _ rfl

theorem Writes.remapStream {bits : A → List Bool} {f : A → Nat → Nat} {M : A → Nat}
    (hb : Writes s bits) (hM : Counts s M)
    (hf : Counts (indexedWord s) (fun v => f v.1 v.2))
    (hbound : ∀ a v, v < (bits a).length → f a v ≤ M a) :
    Writes s (fun a => ReverseGame.remapStream (f a) (bits a)) := by
  let st : A → Nat → List Bool := fun a i =>
    let p := remapStreamAux (f a) i (bits a, [])
    frame p.1 p.2
  have hstart : Writes s (fun a => st a 0) := hb.pair (Writes.fixed s [])
  have hstep : ∀ (u : Rows (fun a => (bits a).length) → List Bool),
      Writes u (fun z => s z.1) → Counts u (fun z => z.2.val) →
      Writes u (fun z => st z.1 z.2.val) → Writes u (fun z => st z.1 (z.2.val + 1)) := by
    intro u src _ hold
    obtain ⟨_, hrem, hout⟩ := hold.readFrame_parts
    have hge3 := (Counts.constant u 3).le hrem.length
    have b0 := hrem.bit (Counts.constant u 0)
    have b1 := hrem.bit (Counts.constant u 1)
    have b2 := hrem.bit (Counts.constant u 2)
    have hrest := hrem.drop (Counts.constant u 3)
    have hu := hrest.readUnary_ok
    have hval := hrest.readUnary_val
    have htail := hrest.readUnary_rest
    let valFn := fun z : Rows (fun a => (bits a).length) =>
      ((readUnary (((readFrame (st z.1 z.2.val)).map Prod.fst).getD [] |>.drop 3)).map Prod.fst).getD 0
    have hfv := hf.pull (fun z => (z.1, valFn z)) (hval.unary.append src)
    let onEnd := (Writes.fixed u []).pair hout
    let onLit := hrest.pair ((hout.append (Writes.fixed u [false, false])).append b2)
    let onInp := Writes.branch hu (htail.pair ((hout.append (Writes.fixed u [false, true, false])).append hfv.unary)) onEnd
    let onNeg := hrest.pair (hout.append (Writes.fixed u [false, true, true]))
    let onGrp := Writes.branch hu (htail.pair (((hout.append (Writes.fixed u [true, false])).append b2).append hval.unary)) onEnd
    let body := Writes.branch b0
      (Writes.branch b1 onEnd onGrp)
      (Writes.branch b1 (Writes.branch b2 onNeg onInp) onLit)
    refine (Writes.branch hge3 body onEnd).eq fun z => ?_
    have hsucc : ∀ (t : Nat) (p : List Bool × List Bool),
        remapStreamAux (f z.1) (t + 1) p =
          let q := remapStreamAux (f z.1) t p
          remapStep (f z.1) q.1 q.2 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih => intro p; exact ih (remapStep (f z.1) p.1 p.2)
    dsimp only [st, valFn]
    rw [hsucc z.2.val]
    simp only [readFrame_encode, Option.map_some, Option.getD_some]
    generalize remapStreamAux (f z.1) z.2.val (bits z.1, []) = q
    rcases q with ⟨rem, out⟩
    rcases rem with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, rest⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp [remapStep, List.append_assoc]
    · rfl
    · cases c with
      | false =>
        simp only [remapStep, List.length_cons, show 3 ≤ rest.length + 3 by omega, decide_true, ite_true, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, Bool.false_eq_true, ite_false,
          List.drop_succ_cons, List.drop_zero]
        cases hru : readUnary rest <;> simp [List.append_assoc]
      | true => simp [remapStep]
    · rfl
    · rfl
    · simp only [remapStep, List.length_cons, show 3 ≤ rest.length + 3 by omega, decide_true, ite_true, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Bool.false_eq_true, ite_false,
        List.drop_succ_cons, List.drop_zero]
      cases hru : readUnary rest <;> simp [List.append_assoc]
    · rfl
    · rfl
  have hcap := hb.length.mul (hM.add (Counts.constant s 2)) |>.mul (Counts.constant s 2) |>.add (Counts.constant s 1)
  have hle : ∀ a i, i ≤ (bits a).length →
      (st a i).length ≤ (bits a).length * (M a + 2) * 2 + 1 := by
    intro a i _
    have h := remapStreamAux_bound (f a) (M a) i (bits a) [] (hbound a)
    simp only [st, frame, List.length_append, unary_length, List.length_nil, Nat.zero_add] at h ⊢
    omega
  have hfin := Writes.boundedSteps hb.length hcap st hstart hstep hle
  exact (hfin.readFrame_parts.2.2).eq fun a => by simp [st, ReverseGame.remapStream]

end Writers

end NPOracle.BitEmit

namespace NPOracle.ReverseGame

open Turing StateTransition Polynomial ThresholdEncoding ActualRankEncoding
  SATQueryCertificate BitEmit TodaExistential.Timed ProjectionBucket

/-! ### `RawCircuitTM` total halting & `eval_circuit_writer` -/

private def rawCfg (l : Option RawCircuitTM.Label) (s : FormulaCompilerTM.Stacks)
    (wires : List Bool) : RawCircuitTM.Cfg :=
  ⟨l, RawCircuitTM.clear, fun j => match j with
    | .compiler r => (FormulaCompilerTM.config none FormulaCompilerTM.clear s).stk r
    | .wires => wires
    | _ => []⟩

private theorem rawCircuit_inputWidth_halt (k : Nat) (s : FormulaCompilerTM.Stacks) :
    ∃ c : RawCircuitTM.Cfg, c.l = none ∧
      Nonempty (EvalsToInTime RawCircuitTM.machine.step
        (rawCfg (some .inputWidth) { s with source := List.replicate k true } []) (some c) (k + 1)) := by
  induction k generalizing s with
  | zero => exact ⟨_, rfl, ⟨⟨⟨1, rfl⟩, le_rfl⟩⟩⟩
  | succ k ih =>
    obtain ⟨c, hl, ⟨r⟩⟩ := ih { s with width := () :: s.width }
    have hstep : RawCircuitTM.machine.step
        (rawCfg (some .inputWidth) { s with source := List.replicate (k + 1) true } []) =
        some (rawCfg (some .inputWidth) { s with source := List.replicate k true, width := () :: s.width } []) := by
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _)
      funext j; cases j with | compiler r => cases r <;> rfl | wires | results | displaced => rfl
    exact ⟨c, hl, ⟨EvalsToInTime.trans RawCircuitTM.machine.step 1 (k + 1) _ _ (some c)
      ⟨⟨1, hstep⟩, le_rfl⟩ r⟩⟩

private theorem rawCircuit_inputBits_halt (xs : List Bool) (n : Nat) (hlt : xs.length < n)
    (s : FormulaCompilerTM.Stacks) (wires : List Bool) :
    ∃ c : RawCircuitTM.Cfg, c.l = none ∧
      Nonempty (EvalsToInTime RawCircuitTM.machine.step
        (rawCfg (some .inputBits) { s with source := xs, width := List.replicate n () } wires) (some c) (xs.length + 1)) := by
  induction xs generalizing n s wires with
  | nil =>
    cases n with
    | zero => omega
    | succ n => exact ⟨_, rfl, ⟨⟨⟨1, rfl⟩, le_rfl⟩⟩⟩
  | cons b xs ih =>
    cases n with
    | zero => simp at hlt
    | succ n =>
      obtain ⟨c, hl, ⟨r⟩⟩ := ih n (by simpa using hlt) { s with scratch := () :: s.scratch } (b :: wires)
      have hstep : RawCircuitTM.machine.step
          (rawCfg (some .inputBits) { s with source := b :: xs, width := List.replicate (n + 1) () } wires) =
          some (rawCfg (some .inputBits) { s with source := xs, width := List.replicate n (), scratch := () :: s.scratch } (b :: wires)) := by
        cases b
        · apply congrArg some; apply congrArg (TM2.Cfg.mk _ _)
          funext j; cases j with | compiler r => cases r <;> rfl | wires | results | displaced => rfl
        · apply congrArg some; apply congrArg (TM2.Cfg.mk _ _)
          funext j; cases j with | compiler r => cases r <;> rfl | wires | results | displaced => rfl
      exact ⟨c, hl, ⟨EvalsToInTime.trans RawCircuitTM.machine.step 1 (xs.length + 1) _ _ (some c)
        ⟨⟨1, hstep⟩, le_rfl⟩ r⟩⟩

private theorem rawCircuit_load_prefix (n : Nat) (xs : List Bool) (s : FormulaCompilerTM.Stacks) :
    Nonempty (EvalsToInTime RawCircuitTM.machine.step
      (rawCfg (some .inputWidth) { s with source := unary n ++ xs } [])
      (some (rawCfg (some .inputBits) { s with source := xs, width := List.replicate n () ++ s.width } [])) (n + 1)) := by
  induction n generalizing s with
  | zero =>
    have hstep : RawCircuitTM.machine.step
        (rawCfg (some .inputWidth) { s with source := unary 0 ++ xs } []) =
        some (rawCfg (some .inputBits) { s with source := xs, width := s.width } []) := by
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _)
      funext j; cases j with | compiler r => cases r <;> rfl | wires | results | displaced => rfl
    exact ⟨⟨⟨1, hstep⟩, le_rfl⟩⟩
  | succ n ih =>
    obtain ⟨r⟩ := ih { s with width := () :: s.width }
    have h1 : RawCircuitTM.machine.step
        (rawCfg (some .inputWidth) { s with source := unary (n + 1) ++ xs } []) =
        some (rawCfg (some .inputWidth) { s with source := unary n ++ xs, width := () :: s.width } []) := by
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _)
      funext j; cases j with | compiler r => cases r <;> rfl | wires | results | displaced => rfl
    refine ⟨EvalsToInTime.trans RawCircuitTM.machine.step 1 (n + 1) _ _ _ ⟨⟨1, h1⟩, le_rfl⟩ ?_⟩
    simpa [List.replicate_succ', List.append_assoc] using r

theorem rawCircuit_halts_total (w : List Bool) :
    ∃ c : RawCircuitTM.Cfg, c.l = none ∧
      Nonempty (EvalsToInTime RawCircuitTM.machine.step (initList RawCircuitTM.machine w)
        (some c) (32 * (w.length + 1) ^ 2)) ∧
      (∀ (n : Nat) (x : Transcript n) (C : BooleanCircuit n) (suf : List Bool),
        w = RawCircuitTM.input x (encodeCircuit C ++ suf) → c.stk .results = [C.eval x]) := by
  have huniq : ∀ {c₁ c₂ : RawCircuitTM.Cfg} {t₁ t₂ : Nat},
      c₁.l = none → c₂.l = none →
      EvalsToInTime RawCircuitTM.machine.step (initList RawCircuitTM.machine w) (some c₁) t₁ →
      EvalsToInTime RawCircuitTM.machine.step (initList RawCircuitTM.machine w) (some c₂) t₂ →
      c₁ = c₂ := by
    intro c₁ c₂ _ _ h1 h2 r1 r2
    have s1 : RawCircuitTM.machine.step c₁ = none := by cases c₁; cases h1; rfl
    have s2 : RawCircuitTM.machine.step c₂ = none := by cases c₂; cases h2; rfl
    exact Part.mem_unique (mem_eval.mpr ⟨reaches_of_evalsTo _ r1.toEvalsTo, s1⟩)
      (mem_eval.mpr ⟨reaches_of_evalsTo _ r2.toEvalsTo, s2⟩)
  have hspec (c : RawCircuitTM.Cfg) (hl : c.l = none)
      (r : EvalsToInTime RawCircuitTM.machine.step (initList RawCircuitTM.machine w) (some c) (32 * (w.length + 1) ^ 2)) :
      ∀ (n : Nat) (x : Transcript n) (C : BooleanCircuit n) (suf : List Bool),
        w = RawCircuitTM.input x (encodeCircuit C ++ suf) → c.stk .results = [C.eval x] := by
    intro n x C suf hw
    subst hw
    obtain ⟨⟨r2⟩, _⟩ := RawCircuitTM.decode_and_evaluate_quadratic (readCircuit_encode C suf) x
    rw [huniq hl rfl r r2]; rfl
  have hinit : ∀ (bs : List Bool),
      initList RawCircuitTM.machine bs = rawCfg (some .inputWidth) { source := bs } [] := by
    intro bs; unfold initList rawCfg; congr 1; funext j
    cases j with | compiler r => cases r <;> rfl | wires | results | displaced => rfl
  cases hu : readUnary w with
  | none =>
    have hall := (readUnary_none_iff w).mp hu
    obtain ⟨c, hl, ⟨r⟩⟩ := rawCircuit_inputWidth_halt w.length {}
    rw [← hall, ← hinit] at r
    have rt : EvalsToInTime _ _ _ (32 * (w.length + 1) ^ 2) := ⟨r.toEvalsTo, r.steps_le_m.trans (by nlinarith)⟩
    exact ⟨c, hl, ⟨rt⟩, hspec c hl rt⟩
  | some p =>
    obtain ⟨n, rest⟩ := p
    have hw := readUnary_eq_append hu
    by_cases hlen : n ≤ rest.length
    · let x : Transcript n := fun i => rest[i.val]'(i.isLt.trans_le hlen)
      have hx : List.ofFn x = rest.take n := by
        apply List.ext_getElem (by simp [hlen]); intro i _ _; simp [x]
      have hin : w = RawCircuitTM.input x (rest.drop n) := by
        rw [hw, RawCircuitTM.input, hx, List.append_assoc, List.take_append_drop]
      rw [hin]
      cases hc : readCircuit n (rest.drop n) with
      | none =>
        obtain ⟨c, hl, _, ⟨r⟩⟩ := RawCircuitTM.reject_malformed_body hc x
        have hdrop : (rest.drop n).length ≤ (RawCircuitTM.input x (rest.drop n)).length := by
          simp [RawCircuitTM.input, unary_length]; omega
        have hnle : n ≤ (RawCircuitTM.input x (rest.drop n)).length := by
          simp [RawCircuitTM.input, unary_length]; omega
        have hbd : 3 * n + 3 + FormulaCompilerTM.circuitParseBudget n (rest.drop n).length + 1 ≤
            32 * ((RawCircuitTM.input x (rest.drop n)).length + 1) ^ 2 := by
          unfold FormulaCompilerTM.circuitParseBudget; nlinarith
        have rt : EvalsToInTime _ _ _ (32 * ((RawCircuitTM.input x (rest.drop n)).length + 1) ^ 2) :=
          ⟨r.toEvalsTo, r.steps_le_m.trans hbd⟩
        exact ⟨c, hl, ⟨rt⟩, fun n' x' C' suf' heq => by
          obtain ⟨⟨r2⟩, _⟩ := RawCircuitTM.decode_and_evaluate_quadratic (readCircuit_encode C' suf') x'
          have hrt2 : EvalsToInTime RawCircuitTM.machine.step
              (initList RawCircuitTM.machine (RawCircuitTM.input x' (encodeCircuit C' ++ suf')))
              (some c) (32 * ((RawCircuitTM.input x' (encodeCircuit C' ++ suf')).length + 1) ^ 2) := heq ▸ rt
          have hec : c = RawCircuitTM.result suf' (C'.eval x') :=
            Part.mem_unique
              (mem_eval.mpr ⟨reaches_of_evalsTo _ hrt2.toEvalsTo, by cases c; cases hl; rfl⟩)
              (mem_eval.mpr ⟨reaches_of_evalsTo _ r2.toEvalsTo, rfl⟩)
          rw [hec]; rfl⟩
      | some q =>
        obtain ⟨⟨r⟩, _⟩ := RawCircuitTM.decode_and_evaluate_quadratic hc x
        exact ⟨RawCircuitTM.result q.2 (q.1.eval x), rfl, ⟨r⟩, fun n' x' C' suf' heq => by
          have h1 := congrArg readUnary heq
          simp [RawCircuitTM.input, List.append_assoc, readUnary_encode] at h1
          obtain ⟨rfl, hr⟩ := h1
          have h2 : List.ofFn x = List.ofFn x' := by
            have := congrArg (List.take n) hr; simpa using this
          have h3 : rest.drop n = encodeCircuit C' ++ suf' := by
            have := congrArg (List.drop n) hr; simpa using this
          rw [h3, readCircuit_encode] at hc
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hc)
          have hxe : x = x' := funext fun i => by
            have := congrArg (fun l => l[i.val]?) h2; simpa using this
          subst hxe; rfl⟩
    · obtain ⟨r1⟩ := rawCircuit_load_prefix n rest {}
      obtain ⟨c, hl, ⟨r2⟩⟩ := rawCircuit_inputBits_halt rest n (by omega) {} []
      simp only [List.append_nil] at r1
      have r := EvalsToInTime.trans RawCircuitTM.machine.step (n + 1) (rest.length + 1) _ _ (some c) r1 r2
      rw [← hinit, ← hw] at r
      have hwl : w.length = n + 1 + rest.length := by rw [hw]; simp [unary_length]
      have rt : EvalsToInTime _ _ _ (32 * (w.length + 1) ^ 2) :=
        ⟨r.toEvalsTo, r.steps_le_m.trans (by nlinarith)⟩
      exact ⟨c, hl, ⟨rt⟩, hspec c hl rt⟩

theorem rawCircuit_generator :
    ∃ G : Generator, ∀ {n : Nat} (C : BooleanCircuit n) (x : Transcript n) (suf : List Bool),
      G.generate (RawCircuitTM.input x (encodeCircuit C ++ suf)) = [C.eval x] := by
  let M := RawCircuitTM.machine
  let slots := BitMachineClean.workSlots M
  let sLen : Nat := slots.length
  let mBnd : Nat := StackRunSize.machineBound M
  let clk : Polynomial Nat :=
    (C 32 * (X + 1) ^ 2) +
    C sLen * (X + (C 32 * (X + 1) ^ 2) * C mBnd + 1) + C 3
  let gen : List Bool → List Bool := fun w => (Classical.choose (rawCircuit_halts_total w)).stk .results
  refine ⟨⟨BitMachineClean.machine M slots, rfl, rfl, gen, clk, fun w => ?_⟩, fun C x suf => ?_⟩
  · have hc := Classical.choose_spec (rawCircuit_halts_total w)
    have hcl := BitMachineClean.clean_clock M w (Classical.choose (rawCircuit_halts_total w))
      (32 * (w.length + 1) ^ 2) hc.2.1 hc.1
    change Nonempty (TM2OutputsInTime (BitMachineClean.machine M slots) w (some (gen w)) (clk.eval w.length))
    have hclk : ∀ a b n : Nat,
        32 * (n + 1) ^ 2 + a * (n + 32 * (n + 1) ^ 2 * b + 1) + 3 =
        ((C 32 * (X + 1) ^ 2) + C a * (X + (C 32 * (X + 1) ^ 2) * C b + 1) + C 3).eval n := by
      intro a b n
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact (hclk sLen mBnd w.length) ▸ hcl
  · exact (Classical.choose_spec (rawCircuit_halts_total _)).2.2 _ x C suf rfl

theorem Tests.evalCircuit {A : Type} {s : A → List Bool} {n : A → Nat}
    {C : ∀ a, BooleanCircuit (n a)} {x : ∀ a, Transcript (n a)}
    (hn : Counts s n)
    (hc : Writes s (fun a => encodeCircuit (C a)))
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => (C a).eval (x a)) := by
  obtain ⟨G, hG⟩ := rawCircuit_generator
  exact (((hn.unary.append hx).append hc).map ⟨G, rfl⟩).eq fun a => by
    simpa [RawCircuitTM.input] using hG (C a) (x a) []

end NPOracle.ReverseGame
