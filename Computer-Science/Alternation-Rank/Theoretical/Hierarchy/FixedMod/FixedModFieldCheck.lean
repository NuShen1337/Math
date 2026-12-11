import Theoretical.Hierarchy.FixedMod.FixedModFieldClock
import Theoretical.Hierarchy.Advice.RawParityFixedTopology
import Theoretical.Hierarchy.Field.AffineLocalArithmetization
import Theoretical.Machines.SAT.RawSATBatchMachineTrace
import Theoretical.Witness.MultiRoundSimBinary
import Theoretical.Hierarchy.Advice.AdviceTests

open scoped BigOperators

namespace NPOracle.FixedModField

open Polynomial (C X eval_add eval_mul eval_comp eval_C eval_X eval_one)
open BitEmit BitOracleTime BitQuerySubstitution RawSATBatch SATQueryCertificate
  ThresholdEncoding LocalArithmetization AdaptiveSATBlocks FixedModCounting
  RawParityWitnessVerifierTM RawParityWitnessVerifierTM.UniformCheck
  TodaExistential.Timed BinaryResidue PaddedBatch
open FixedModUniform (modLanguage modCount emit_counting_circuit mod_residue_shift_writer
  binaryValue_counts eventCount_congr_equiv eventCount_binaryValue_lt)

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

private theorem parity_accepted_tail_eq (w : List Bool) :
    acceptedTailCount (parityConstraints w.length) (List.ofFn w.get) (parityTailWidth w.length) =
      rawParityWitnessCount w := by
  unfold parityConstraints parityTailWidth
  exact parity_gate_boolean_witness_count w

/-! ### Uniform field-coordinate recovery as shifted `modLanguage p` queries -/

structure CoordArg (p : Nat) where
  n : Nat
  h : Nat
  rem : Nat
  l : Nat
  m : Coeffs p h
  hist : Fin l → Coeffs p h
  coord : Fin h

def encodeCoordArg (p : Nat) (a : CoordArg p) : List Bool :=
  unary a.n ++ unary a.h ++ unary a.rem ++ unary a.l ++ unary a.coord.val ++
    encodeCoeffs p a.m ++ (List.finRange a.l).flatMap fun i => encodeCoeffs p (a.hist i)

theorem encodeCoordArg_length (p : Nat) (a : CoordArg p) :
    (encodeCoordArg p a).length ≤ 6 + a.n + 2 * a.h + a.rem + a.l + (a.l + 1) * (a.h * dBits p) := by
  have h1 : ((List.finRange a.l).flatMap fun i => encodeCoeffs p (a.hist i)).length =
      a.l * (a.h * dBits p) := by
    simp [List.length_flatMap, encodeCoeffs_length]
  simp only [encodeCoordArg, List.length_append, unary_length, encodeCoeffs_length, h1, Nat.add_mul,
    Nat.one_mul]
  have := a.coord.isLt
  omega

private theorem flatMap_slice {α : Type} (b : Nat) (f : α → List Bool)
    (hlen : ∀ x, (f x).length = b) (xs : List α) :
    ∀ (k : Nat) (hk : k < xs.length), ((xs.flatMap f).drop (k * b)).take b = f (xs[k]'hk) := by
  induction xs with
  | nil => intro _ hk; exact (Nat.not_lt_zero _ hk).elim
  | cons x xs ih =>
    intro k hk
    cases k with
    | zero => simp [List.flatMap_cons, hlen x]
    | succ k =>
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hlen x)]
      exact ih k (Nat.lt_of_succ_lt_succ hk)

theorem encodeCoordArg_writer {p : Nat} {A : Type} {s : A → List Bool} (arg : A → CoordArg p)
    (hn : Counts s (fun a => (arg a).n)) (hh : Counts s (fun a => (arg a).h))
    (hrem : Counts s (fun a => (arg a).rem)) (hl : Counts s (fun a => (arg a).l))
    (hc : Counts s (fun a => (arg a).coord.val))
    (hm : Writes s (fun a => encodeCoeffs p (arg a).m))
    (hhist : Writes (rowInput s (fun a => (arg a).l)) (fun z => encodeCoeffs p ((arg z.1).hist z.2))) :
    Writes s (fun a => encodeCoordArg p (arg a)) := by
  have hfl := Writes.rows hl (fun a i => encodeCoeffs p ((arg a).hist i)) hhist
  exact (((((hn.unary.append hh.unary).append hrem.unary).append hl.unary).append
    hc.unary).append hm).append hfl |>.eq fun _ => by simp [encodeCoordArg, List.append_assoc]

def decodeShiftedResidue (p : Nat) (ans : Fin p → Bool) : ZMod p :=
  let k := firstTrueIdx p (fun r => !ans r)
  ((if k < p then k else 0 : Nat) : ZMod p)

theorem decodeShiftedResidue_eq {p : Nat} (ans : Fin p → Bool) (r : Fin p)
    (hr : readResidue ans = some r) : decodeShiftedResidue p ans = (r.val : ZMod p) := by
  have hft : firstTrueIdx p (fun i => !ans i) = r.val := by
    simp [firstTrueIdx, readResidue] at hr ⊢; rw [hr]; rfl
  simp [decodeShiftedResidue, hft, r.isLt]

def decodeFieldElem (p : Nat) {h : Nat} (ans : Transcript (h * p)) : Coeffs p h :=
  fun c => decodeShiftedResidue p (readTable ans c)

theorem decodeFieldElem_writer (p : Nat) {A : Type} {s : A → List Bool} {h : A → Nat}
    (hh : Counts s h) (ans : ∀ a, Transcript (h a * p))
    (hans : Writes s (fun a => List.ofFn (ans a))) :
    Writes s (fun a => encodeCoeffs p (decodeFieldElem p (ans a))) := by
  apply encodeCoeffs_writer p hh
  have hrow := Writes.subrow (m := fun z : Rows h => h z.1) (n := fun _ => p)
    (Counts.constant _ p) (hans.row h) Sigma.snd (Counts.column s h)
  have hft := firstTrueIdx_counts (Counts.constant (rowInput s h) p)
    (fun (z : Rows h) (r : Fin p) => !readTable (ans z.1) z.2 r)
    (Tests.digit (f := fun w : Rows (fun _ : Rows h => p) => readTable (ans w.1.1) w.1.2)
      (hrow.row _) Sigma.snd (Counts.column _ _)).not
  exact ((counts_ite (hft.lt (Counts.constant _ p)) hft (Counts.constant _ 0)).mod
    (Counts.constant _ p)).same fun z => by
      dsimp only [decodeFieldElem, decodeShiftedResidue]
      by_cases hlt : firstTrueIdx p (fun r => !readTable (ans z.1) z.2 r) < p <;>
        simp [hlt, ZMod.val_natCast]

theorem modCoordQuery_exists (p : Nat) [Fact p.Prime] :
    ∃ (q : ℕ → ∀ (h : ℕ), ℕ → ∀ (l : ℕ), Coeffs p h → (Fin l → Coeffs p h) → Fin h → Fin p → List Bool)
      (B : Polynomial Nat),
      Writes (rowInput (encodeCoordArg p) (fun _ => p))
        (fun z => q z.1.n z.1.h z.1.rem z.1.l z.1.m z.1.hist z.1.coord z.2) ∧
      (∀ n h rem l m hist c r,
        (q n h rem l m hist c r).length ≤ B.eval (n + h + rem + l)) ∧
      (∀ n h, 0 < h → ∀ rem l (m : Coeffs p h) [Fact (Irreducible (monicCand p h m))]
        (hist : Fin l → Coeffs p h) (ans : Transcript (h * p)),
        (∀ c r, ans (finProdFinEquiv (c, r)) =
          characteristic (modLanguage p) (q n h rem l m hist c r)) →
        quotVal p m (decodeFieldElem p ans) =
          SumCheck.partialSum (traceValue (parityConstraints n))
            ((List.ofFn hist).map (quotVal p m)) rem) := by
  have hp : p.Prime := Fact.out
  have hleP : p ≤ 2 ^ dBits p := Nat.le_pow_clog (by decide) p
  have parse : ∀ {X : Type} {sx : X → List Bool} (f : X → CoordArg p),
      Writes sx (fun x => encodeCoordArg p (f x)) →
      Counts sx (fun x => (f x).n) ∧ Counts sx (fun x => (f x).h) ∧
      Counts sx (fun x => (f x).rem) ∧ Counts sx (fun x => (f x).l) ∧
      Counts sx (fun x => (f x).coord.val) ∧
      Writes sx (fun x => encodeCoeffs p (f x).m) ∧
      Writes (rowInput sx (fun x => (f x).l)) (fun z => encodeCoeffs p ((f z.1).hist z.2)) := by
    intro X sx f hf
    obtain ⟨hn, w0⟩ := Writes.splitUnary (n := fun x => (f x).n)
      (w := fun x => unary (f x).h ++ unary (f x).rem ++ unary (f x).l ++ unary (f x).coord.val ++
        encodeCoeffs p (f x).m ++ (List.finRange (f x).l).flatMap fun i => encodeCoeffs p ((f x).hist i))
      (hf.eq fun _ => by simp [encodeCoordArg, List.append_assoc])
    obtain ⟨hh, w1⟩ := Writes.splitUnary (n := fun x => (f x).h)
      (w := fun x => unary (f x).rem ++ unary (f x).l ++ unary (f x).coord.val ++
        encodeCoeffs p (f x).m ++ (List.finRange (f x).l).flatMap fun i => encodeCoeffs p ((f x).hist i))
      (w0.eq fun _ => by simp [List.append_assoc])
    obtain ⟨hrem, w2⟩ := Writes.splitUnary (n := fun x => (f x).rem)
      (w := fun x => unary (f x).l ++ unary (f x).coord.val ++
        encodeCoeffs p (f x).m ++ (List.finRange (f x).l).flatMap fun i => encodeCoeffs p ((f x).hist i))
      (w1.eq fun _ => by simp [List.append_assoc])
    obtain ⟨hl, w3⟩ := Writes.splitUnary (n := fun x => (f x).l)
      (w := fun x => unary (f x).coord.val ++
        encodeCoeffs p (f x).m ++ (List.finRange (f x).l).flatMap fun i => encodeCoeffs p ((f x).hist i))
      (w2.eq fun _ => by simp [List.append_assoc])
    obtain ⟨hc, w4⟩ := Writes.splitUnary (n := fun x => (f x).coord.val)
      (w := fun x => encodeCoeffs p (f x).m ++
        (List.finRange (f x).l).flatMap fun i => encodeCoeffs p ((f x).hist i))
      (w3.eq fun _ => by simp [List.append_assoc])
    let mLen (x : X) := (f x).h * dBits p
    have hmL : Counts sx mLen := hh.mul (Counts.constant sx (dBits p))
    have hm : Writes sx (fun x => encodeCoeffs p (f x).m) :=
      (w4.take hmL).eq fun x => List.take_left' (encodeCoeffs_length p (f x).m)
    have hfl : Writes sx (fun x => (List.finRange (f x).l).flatMap fun i => encodeCoeffs p ((f x).hist i)) :=
      (w4.drop hmL).eq fun x => List.drop_left' (encodeCoeffs_length p (f x).m)
    let fl (x : X) := (f x).l
    have hhist : Writes (rowInput sx fl) (fun z => encodeCoeffs p ((f z.1).hist z.2)) :=
      (((hfl.row fl).drop ((Counts.column sx fl).mul (hmL.row fl))).take (hmL.row fl)).eq fun z => by
        exact (flatMap_slice ((f z.1).h * dBits p) (fun i : Fin (f z.1).l => encodeCoeffs p ((f z.1).hist i))
          (fun _ => encodeCoeffs_length p _) (List.finRange (f z.1).l) z.2.val
          (by rw [List.length_finRange]; exact z.2.isLt)).trans (by simp)
    exact ⟨hn, hh, hrem, hl, hc, hm, hhist⟩
  let mW (a : CoordArg p) := a.rem + dBits p
  let Z := Σ a : CoordArg p, Transcript (mW a)
  let sZ (z : Z) := frame (encodeCoordArg p z.1) (List.ofFn z.2)
  have hmW : Counts (encodeCoordArg p) mW := by
    obtain ⟨_, _, hrem, _, _, _, _⟩ := parse id (Writes.input _)
    exact hrem.add (Counts.constant _ (dBits p))
  let pred (a : CoordArg p) (y : Transcript (mW a)) : Bool :=
    let pr := readPair (m := a.rem) (n := dBits p) y
    let val := traceCode a.m (parityConstraints a.n)
      (List.ofFn a.hist ++ List.ofFn fun j => bitCoeffs p a.h (pr.1 j)) a.coord
    decide (binaryValue pr.2 < val.val)
  have hpred : Tests sZ (fun z => pred z.1 z.2) := by
    obtain ⟨haZ, hyZ⟩ := read_frame (s := sZ) (w := fun z => encodeCoordArg p z.1)
      (r := fun z => List.ofFn z.2) (Writes.input sZ)
    obtain ⟨hn, hh, hrem, hl, hc, hm, hhist⟩ := parse Sigma.fst haZ
    obtain ⟨hz, hcopy⟩ := Writes.blocks (n := fun _ => dBits p) hrem hyZ
    let tot (z : Z) := z.1.l + z.1.rem
    let xs (z : Z) (i : Fin (tot z)) : Coeffs p z.1.h :=
      if hi : i.val < z.1.l then z.1.hist ⟨i.val, hi⟩
      else bitCoeffs p z.1.h ((readPair (m := z.1.rem) (n := dBits p) z.2).1
        ⟨i.val - z.1.l, by have := i.isLt; dsimp [tot] at this; omega⟩)
    have hxs : Writes (rowInput sZ tot) (fun u => encodeCoeffs p (xs u.1 u.2)) := by
      have hsrc := (Writes.input sZ).row tot
      refine Writes.decideCases ((Counts.column sZ tot).lt (hl.row tot)) ?_ ?_
      · have hci : Counts (fun b : {u : Rows tot // u.2.val < u.1.1.l} => rowInput sZ tot b.1)
            (fun b => b.1.2.val) := (Counts.column sZ tot).reindex Subtype.val
        refine (hhist.pull (fun b : {u : Rows tot // u.2.val < u.1.1.l} => ⟨b.1.1, ⟨b.1.2.val, b.2⟩⟩)
          (hci.unary.append (hsrc.reindex Subtype.val))).eq fun b => by simp [xs, b.2]
      · have hci : Counts (fun b : {u : Rows tot // ¬u.2.val < u.1.1.l} => rowInput sZ tot b.1)
            (fun b => b.1.2.val) := (Counts.column sZ tot).reindex Subtype.val
        have hli : Counts (fun b : {u : Rows tot // ¬u.2.val < u.1.1.l} => rowInput sZ tot b.1)
            (fun b => b.1.1.1.l) := (hl.row tot).reindex Subtype.val
        have hbi := Tests.digit (f := fun b : {u : Rows tot // ¬u.2.val < u.1.1.l} =>
            (readPair (m := b.1.1.1.rem) (n := dBits p) b.1.1.2).1)
          ((hz.row tot).reindex Subtype.val)
          (fun b => ⟨b.1.2.val - b.1.1.1.l, by
            have htot : b.1.2.val < b.1.1.1.l + b.1.1.1.rem := b.1.2.isLt
            have := b.2; omega⟩)
          (hci.sub hli)
        exact (bitCoeffs_writer p ((hh.row tot).reindex Subtype.val) hbi).eq fun b => by simp [xs, b.2]
    have htr : Writes sZ (fun z => encodeCoeffs p (traceCode z.1.m (parityConstraints z.1.n)
        (List.ofFn z.1.hist ++ List.ofFn fun j => bitCoeffs p z.1.h ((readPair (m := z.1.rem) (n := dBits p) z.2).1 j)))) :=
      (traceCode_writer p hh hm (parity_constraints_writer hn) (hl.add hrem) xs hxs).eq fun z => by
        apply congrArg (encodeCoeffs p); apply congrArg (traceCode _ _)
        apply List.ext_getElem?; intro i
        rw [List.getElem?_append, List.getElem?_ofFn, List.getElem?_ofFn, List.getElem?_ofFn]
        by_cases hi : i < z.1.l
        · simp only [xs, hi, ↓reduceDIte, List.length_ofFn, show i < z.1.l + z.1.rem by omega, ite_true]
        · by_cases hj : i - z.1.l < z.1.rem
          · simp only [xs, hi, hj, ↓reduceDIte, List.length_ofFn, show i < z.1.l + z.1.rem by omega, ite_false]
          · simp only [hi, hj, ↓reduceDIte, List.length_ofFn, show ¬i < z.1.l + z.1.rem by omega, ite_false]
    have hval := coeffAt_counts p hh htr (fun z => z.1.coord) hc
    have hcp := binaryValue_counts (Counts.constant sZ (dBits p)) (Counts.constant sZ (2 ^ dBits p))
      (fun z => (readPair (m := z.1.rem) (n := dBits p) z.2).2) hcopy
    exact hcp.lt hval
  obtain ⟨rawQ, hrawW, _, hrawCnt⟩ := emit_counting_circuit hmW pred hpred
  obtain ⟨P0, hP0⟩ := hrawW.length.bound
  obtain ⟨shift, hshiftW, hshiftCnt, hshiftRec, Ps, hPs⟩ := mod_residue_shift_writer p hp.pos
  let q n h rem l m hist c r := shift (rawQ ⟨n, h, rem, l, m, hist, c⟩) r
  let encB : Polynomial Nat := C 6 + C 5 * X + (X + C 1) * (X * C (dBits p))
  refine ⟨q, Ps.comp (P0.comp encB), ?_, ?_, ?_⟩
  · exact hshiftW.pull (fun z : Rows (fun _ : CoordArg p => p) => (rawQ z.1, z.2))
      ((Counts.column (encodeCoordArg p) (fun _ => p)).unary.append (hrawW.row _))
  · intro n h rem l m hist c r
    let a : CoordArg p := ⟨n, h, rem, l, m, hist, c⟩
    dsimp only [q]; rw [eval_comp, eval_comp]
    refine (hPs (rawQ a) r).trans (nat_polynomial_eval_monotone Ps ((hP0 a).trans
      (nat_polynomial_eval_monotone P0 ?_)))
    have hl' := encodeCoordArg_length p a
    simp only [encB, eval_add, eval_mul, eval_C, eval_X, a] at hl' ⊢
    have hm1 : (l + 1) * (h * dBits p) ≤ (n + h + rem + l + 1) * ((n + h + rem + l) * dBits p) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    omega
  · intro n h hh rem l m _ hist ans hans
    let e := Equiv.ofBijective (quotVal p m) (quotVal_bijective p m)
    rw [show decodeFieldElem p ans = e.symm (SumCheck.partialSum (traceValue (parityConstraints n))
        ((List.ofFn hist).map (quotVal p m)) rem) from funext fun c => ?_]
    · change e (e.symm _) = _; exact e.apply_symm_apply _
    let a : CoordArg p := ⟨n, h, rem, l, m, hist, c⟩
    have hcnt : rawParityWitnessCount (rawQ a) =
        ∑ z : Transcript rem, (traceCode m (parityConstraints n)
          (List.ofFn hist ++ List.ofFn fun j => bitCoeffs p h (z j)) c).val := by
      rw [hrawCnt a]
      let ep : Transcript (rem + dBits p) ≃ Transcript rem × Transcript (dBits p) :=
        (Fin.appendEquiv (α := Bool) rem (dBits p)).symm
      rw [eventCount_congr_equiv ep (P := fun y => pred a y = true)
        (Q := fun pr => binaryValue pr.2 < (traceCode m (parityConstraints n)
          (List.ofFn hist ++ List.ofFn fun j => bitCoeffs p h (pr.1 j)) c).val) (fun y => by
          have : readPair (m := rem) (n := dBits p) y = ep y :=
            Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
          simp [pred, this, a])]
      classical
      simp only [eventCount, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hbnd := (ZMod.val_lt (traceCode m (parityConstraints n)
        (List.ofFn hist ++ List.ofFn fun j => bitCoeffs p h (z j)) c)).le.trans hleP
      have hev := eventCount_binaryValue_lt hbnd
      simp only [eventCount, Finset.card_eq_sum_ones, Finset.sum_filter] at hev
      convert hev using 2
    have hrec := hshiftRec (rawQ a)
    have hread : readTable ans c = fun r => characteristic (modLanguage p) (shift (rawQ a) r) :=
      funext fun r => hans c r
    rw [decodeFieldElem, hread, decodeShiftedResidue_eq _ _ hrec, partialSum_eq_sum_coeffs p hh]
    dsimp only [modCount]; rw [hcnt, ZMod.natCast_mod]

/-! ### `OneBatchChecker`, `UniformCheckable`, and `NonAdaptiveSelfReducible` -/

private theorem sum_prior_eq_ratio {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    (∑ x : Ω, uniformPrior Ω x * ((indicator (P x) 1 : Nat) : ℝ)) =
      (eventCount Ω P : ℝ) / Fintype.card Ω := by
  classical
  simp only [uniformPrior, ← Finset.mul_sum, indicator]
  rw [show (∑ x : Ω, ((if P x then (1 : Nat) else 0 : Nat) : ℝ)) = (eventCount Ω P : ℝ) by
    unfold eventCount; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]]
  rw [div_eq_mul_inv, mul_comm]

theorem check_params_writer (p : Nat) [Fact p.Prime] {A : Type} {s : A → List Bool}
    {n : A → Nat} (hn : Counts s n) :
    Counts s (fun a => parityTailWidth (n a)) ∧
    Counts s (fun a => modDegree (n a)) ∧
    Counts s (fun a => checkWidth p (n a)) ∧
    Counts s (fun a => p ^ checkWidth p (n a)) ∧
    Writes s (fun a => encodeCoeffs p (checkModulus p (n a))) := by
  have hr := rounds hn
  have hd := (parity_constraints_writer hn).degree
  have ht := ((((Counts.constant s 16).mul hr).mul hd).add hd).add (Counts.constant s 2)
  obtain ⟨hh, hQ⟩ := fieldWidth_counts p ht
  exact ⟨hr, hd, hh, hQ, findModulus_writer p hh hQ⟩

theorem line_params_writer (p : Nat) [Fact p.Prime] {A : Type} {s : A → List Bool}
    {n : A → Nat} (hn : Counts s n) :
    Counts s (fun a => parityTailWidth (n a)) ∧
    Counts s (fun a => modDegree (n a)) ∧
    Counts s (fun a => lineWidth p (n a)) ∧
    Counts s (fun a => p ^ lineWidth p (n a)) ∧
    Writes s (fun a => encodeCoeffs p (lineModulus p (n a))) := by
  have hr := rounds hn
  have hd := (parity_constraints_writer hn).degree
  obtain ⟨hh, hQ⟩ := fieldWidth_counts p (hd.add (Counts.constant s 2))
  exact ⟨hr, hd, hh, hQ, findModulus_writer p hh hQ⟩

private theorem oneBatchChecker_of_family (p : Nat) [Fact p.Prime]
    (csFam : Nat → List Constraint) (r : Nat → Nat) (h : Nat → Nat)
    (cm : ∀ n, Coeffs p (h n))
    (hparamW : ∀ {A : Type} {s : A → List Bool} {n : A → Nat}, Counts s n →
      Counts s (fun a => r (n a)) ∧
      Counts s (fun a => degreeBound (csFam (n a))) ∧
      Counts s (fun a => h (n a)) ∧
      Counts s (fun a => p ^ h (n a)) ∧
      Writes s (fun a => encodeCoeffs p (cm (n a))))
    (hcsW : ∀ {A : Type} {s : A → List Bool} {n : A → Nat}, Counts s n →
      BinaryResidue.Uniform.GateRows s (fun a => csFam (n a)))
    (hhPos : ∀ n, 0 < h n)
    (hhGt : ∀ n, 16 * r n * degreeBound (csFam n) + degreeBound (csFam n) + 2 ≤ p ^ h n)
    (hcmIrr : ∀ n, Irreducible (monicCand p (h n) (cm n)))
    (q : ℕ → ∀ (hw : ℕ), ℕ → ∀ (l : ℕ), Coeffs p hw → (Fin l → Coeffs p hw) → Fin hw → Fin p → List Bool)
    (Bq : Polynomial Nat)
    (hqW : Writes (rowInput (encodeCoordArg p) (fun _ => p))
      (fun z => q z.1.n z.1.h z.1.rem z.1.l z.1.m z.1.hist z.1.coord z.2))
    (hqLen : ∀ n hw rem l m hist c s, (q n hw rem l m hist c s).length ≤ Bq.eval (n + hw + rem + l))
    (hqRec : ∀ n hw, 0 < hw → ∀ rem l (m : Coeffs p hw) [Fact (Irreducible (monicCand p hw m))]
      (hist : Fin l → Coeffs p hw) (ans : Transcript (hw * p)),
      (∀ c s, ans (finProdFinEquiv (c, s)) = characteristic (modLanguage p) (q n hw rem l m hist c s)) →
      quotVal p m (decodeFieldElem p ans) =
        SumCheck.partialSum (traceValue (csFam n)) ((List.ofFn hist).map (quotVal p m)) rem)
    (hcount : ∀ w : List Bool,
      acceptedTailCount (csFam w.length) (List.ofFn w.get) (r w.length) = rawParityWitnessCount w) :
    Nonempty (OneBatchChecker (modLanguage p)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨shift, hshiftW, _, hshiftRec, Bs, hBs⟩ := mod_residue_shift_writer p hp.pos
  let d (n : Nat) := degreeBound (csFam n)
  let t (n : Nat) := sampleTries (r n)
  let coins (n : Nat) := r n * (t n * sampleBits p (h n))
  let sc (n : Nat) := r n * ((d n + 1) * (h n * p))
  let slots (n : Nat) := p + sc n
  let histAt (w : List Bool) (tape : Fin (r w.length) → Coeffs p (h w.length))
      (i : Fin (r w.length)) (j : Fin (d w.length + 1)) : Fin (w.length + i.val + 1) → Coeffs p (h w.length) :=
    fun k =>
      if hk : k.val < w.length then bitCoeffs p (h w.length) (w.get ⟨k.val, hk⟩)
      else if hi : k.val < w.length + i.val then tape ⟨k.val - w.length, by omega⟩
      else selectNodes p (h w.length) (d w.length) j
  let query (w : List Bool) (cs : Transcript (coins w.length)) (idx : Fin (slots w.length)) : List Bool :=
    if h0 : idx.val < p then shift w ⟨idx.val, h0⟩
    else
      let u1 := finProdFinEquiv.symm (⟨idx.val - p, by have := idx.isLt; dsimp [slots] at this; omega⟩ : Fin (sc w.length))
      let u2 := finProdFinEquiv.symm u1.2
      let u3 := finProdFinEquiv.symm u2.2
      let tape := sampleVec p (h w.length) (r w.length) (t w.length) cs
      q w.length (h w.length) (r w.length - (u1.1.val + 1)) (w.length + u1.1.val + 1)
        (cm w.length) (histAt w tape u1.1 u2.1) u3.1 u3.2
  let post (w : List Bool) (cs : Transcript (coins w.length)) (claim : Bool)
      (ans : Transcript (slots w.length)) : Bool :=
    let pr := readPair (m := p) (n := sc w.length) ans
    let r0 := firstTrueIdx p (fun s => !pr.1 s)
    let tape := sampleVec p (h w.length) (r w.length) (t w.length) cs
    let samples (i : Fin (r w.length)) (j : Fin (d w.length + 1)) : Coeffs p (h w.length) :=
      decodeFieldElem p (readTable (readTable pr.2 i) j)
    decide (r0 < p) && (decide (r0 ≠ 0) == claim) &&
      verifySumCheck p (cm w.length) (csFam w.length)
        (selectNodes p (h w.length) (d w.length))
        (List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k))
        tape samples (scalarCoeffs p (h w.length) r0)
  have hcoins : Counts (id : List Bool → List Bool) (fun w => coins w.length) := by
    obtain ⟨hr, _, _, hQ, _⟩ := hparamW (Writes.input id).length
    exact hr.mul ((hr.add (Counts.constant _ 4)).mul hQ.clog)
  have hslots : Counts (id : List Bool → List Bool) (fun w => slots w.length) := by
    obtain ⟨hr, hd, hh, _, _⟩ := hparamW (Writes.input id).length
    exact (Counts.constant _ p).add (hr.mul ((hd.add (Counts.constant _ 1)).mul (hh.mul (Counts.constant _ p))))
  obtain ⟨Pr, hPr⟩ := unary_bound (hparamW (Writes.input (id : List Bool → List Bool)).length).1
  obtain ⟨Ph, hPh⟩ := unary_bound (hparamW (Writes.input (id : List Bool → List Bool)).length).2.2.1
  let cap := X + Bs + Bq.comp (C 2 * X + C 2 * Pr + Ph + C 1)
  have hqClock : Writes
      (rowInput (fun a : Σ w : List Bool, Transcript (coins w.length) => frame a.1 (List.ofFn a.2))
        (fun a => slots a.1.length))
      (fun z => query z.1.1 z.1.2 z.2) := by
    let A0 := Rows (fun a : Σ w : List Bool, Transcript (coins w.length) => slots a.1.length)
    let s0 := rowInput (fun a : Σ w : List Bool, Transcript (coins w.length) => frame a.1 (List.ofFn a.2))
      (fun a => slots a.1.length)
    have hidx : Counts s0 (fun z => z.2.val) := Counts.column _ _
    obtain ⟨hw, hcs⟩ := read_frame (s := s0) (w := fun z => z.1.1) (r := fun z => List.ofFn z.1.2)
      ((Writes.input _).row _)
    refine Writes.decideCases (hidx.lt (Counts.constant s0 p)) ?_ ?_
    · have hi' : Counts (fun b : {z : A0 // z.2.val < p} => s0 b.1) (fun b => b.1.2.val) :=
        hidx.reindex Subtype.val
      exact (hshiftW.pull (fun b : {z : A0 // z.2.val < p} => (b.1.1.1, ⟨b.1.2.val, b.2⟩))
        (hi'.unary.append (hw.reindex Subtype.val))).eq fun b => by simp [query, b.2]
    · let B1 := {z : A0 // ¬z.2.val < p}
      let s1 (b : B1) := s0 b.1
      have hw1 : Writes s1 (fun b => b.1.1.1) := hw.reindex Subtype.val
      have hcs1 : Writes s1 (fun b => List.ofFn b.1.1.2) := hcs.reindex Subtype.val
      have hidx1 : Counts s1 (fun b => b.1.2.val) := hidx.reindex Subtype.val
      have hi1 : Counts s1 (fun b => b.1.2.val - p) := hidx1.sub (Counts.constant s1 p)
      obtain ⟨hr1, hd1, hh1, hQ1, hm1⟩ := hparamW hw1.length
      have hhp1 := hh1.mul (Counts.constant s1 p)
      have hdhp1 := (hd1.add (Counts.constant s1 1)).mul hhp1
      let off (b : B1) : Fin (sc b.1.1.1.length) :=
        ⟨b.1.2.val - p, by have hlt : b.1.2.val < p + sc b.1.1.1.length := b.1.2.isLt; have := b.2; omega⟩
      have hu1i := hi1.div hdhp1
      have hu1r := hi1.mod hdhp1
      have hu2i := hu1r.div hhp1
      have hu2r := hu1r.mod hhp1
      have hu3i := hu2r.div (Counts.constant s1 p)
      have hu3r := hu2r.mod (Counts.constant s1 p)
      have htape := (sampleVec_writer p hh1 hQ1 hr1 (hr1.add (Counts.constant s1 4))
        (fun b => b.1.1.2) hcs1).2
      let arg (b : B1) : CoordArg p :=
        let u1 := finProdFinEquiv.symm (off b)
        let u2 := finProdFinEquiv.symm u1.2
        let u3 := finProdFinEquiv.symm u2.2
        ⟨b.1.1.1.length, h b.1.1.1.length, r b.1.1.1.length - (u1.1.val + 1),
          b.1.1.1.length + u1.1.val + 1, cm b.1.1.1.length,
          histAt b.1.1.1 (sampleVec p _ _ _ b.1.1.2) u1.1 u2.1, u3.1⟩
      have hlA : Counts s1 (fun b => (arg b).l) := (hw1.length.add hu1i).add (Counts.constant s1 1)
      have hhist : Writes (rowInput s1 (fun b => (arg b).l))
          (fun z => encodeCoeffs p ((arg z.1).hist z.2)) := by
        let al (b : B1) := (arg b).l
        have hk := Counts.column s1 al
        have hsrc := (Writes.input s1).row al
        refine Writes.decideCases (hk.lt (hw1.length.row al)) ?_ ?_
        · let Z1 := {z : Rows al // z.2.val < z.1.1.1.1.length}
          have hk' : Counts (fun z : Z1 => rowInput s1 al z.1) (fun z => z.1.2.val) := hk.reindex Subtype.val
          have hb : Tests (fun z : Z1 => rowInput s1 al z.1)
              (fun z => z.1.1.1.1.1.get ⟨z.1.2.val, z.2⟩) :=
            ((hw1.row al).reindex Subtype.val).bit hk' |>.same fun z => by
              simp [List.getElem?_eq_getElem z.2]
          exact (bitCoeffs_writer p ((hh1.row al).reindex Subtype.val) hb).eq fun z => by
            simp [arg, histAt, z.2]
        · let Z2 := {z : Rows al // ¬z.2.val < z.1.1.1.1.length}
          have hk2 : Counts (fun z : Z2 => rowInput s1 al z.1) (fun z => z.1.2.val) := hk.reindex Subtype.val
          have hadd2 : Counts (fun z : Z2 => rowInput s1 al z.1)
              (fun z => z.1.1.1.1.1.length + (finProdFinEquiv.symm (off z.1.1)).1.val) :=
            ((hw1.length.add hu1i).row al).reindex Subtype.val
          refine Writes.decideCases (hk2.lt hadd2) ?_ ?_
          · let Z3 := {z : Z2 // z.1.2.val < z.1.1.1.1.1.length + (finProdFinEquiv.symm (off z.1.1)).1.val}
            have hk3 : Counts (fun z : Z3 => rowInput s1 al z.1.1) (fun z => z.1.1.2.val) := hk2.reindex Subtype.val
            have hlen3 : Counts (fun z : Z3 => rowInput s1 al z.1.1) (fun z => z.1.1.1.1.1.1.length) :=
              ((hw1.length.row al).reindex Subtype.val).reindex Subtype.val
            have hsub := hk3.sub hlen3
            refine (htape.pull (fun z => ⟨z.1.1.1, ⟨z.1.1.2.val - z.1.1.1.1.1.1.length, by
                dsimp only
                have h1 := z.2; have h2 := z.1.2
                have h3 : (finProdFinEquiv.symm (off z.1.1.1)).1.val < r z.1.1.1.1.1.1.length :=
                  (finProdFinEquiv.symm (off z.1.1.1)).1.isLt
                omega⟩⟩)
              (hsub.unary.append ((hsrc.reindex Subtype.val).reindex Subtype.val))).eq fun z => by
              dsimp only [arg, histAt]; rw [dite_eq_right z.1.2, dite_eq_left z.2]; rfl
          · let Z4 := {z : Z2 // ¬z.1.2.val < z.1.1.1.1.1.length + (finProdFinEquiv.symm (off z.1.1)).1.val}
            have hj2 : Counts (fun z : Z2 => rowInput s1 al z.1) _ := (hu2i.row al).reindex Subtype.val
            have hj' : Counts (fun z : Z4 => rowInput s1 al z.1.1) _ := hj2.reindex Subtype.val
            exact (indexToCoeffs_writer p (((hh1.row al).reindex Subtype.val).reindex Subtype.val)
              (((hQ1.row al).reindex Subtype.val).reindex Subtype.val)
              (hj'.add (Counts.constant _ 1))).eq fun z => by
              dsimp only [arg, histAt, selectNodes]; rw [dite_eq_right z.1.2, dite_eq_right z.2]; rfl
      have harg : Writes s1 (fun b => encodeCoordArg p (arg b)) :=
        encodeCoordArg_writer arg hw1.length hh1 (hr1.sub (hu1i.add (Counts.constant s1 1)))
          hlA hu3i hm1 hhist
      exact (hqW.pull (fun b : B1 => ⟨arg b, (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm (off b)).2).2).2⟩)
        (hu3r.unary.append harg)).eq fun b => by simp [query, b.2, arg, off]
  have hpClock : Tests
      (fun a : Σ w : List Bool, Transcript (coins w.length) × Bool × Transcript (slots w.length) =>
        frame (frame a.1 (List.ofFn a.2.1)) (a.2.2.1 :: List.ofFn a.2.2.2))
      (fun a => post a.1 a.2.1 a.2.2.1 a.2.2.2) := by
    let Z := Σ w : List Bool, Transcript (coins w.length) × Bool × Transcript (slots w.length)
    let sZ (a : Z) := frame (frame a.1 (List.ofFn a.2.1)) (a.2.2.1 :: List.ofFn a.2.2.2)
    obtain ⟨hfr, hrep⟩ := read_frame (s := sZ) (w := fun a => frame a.1 (List.ofFn a.2.1))
      (r := fun a => a.2.2.1 :: List.ofFn a.2.2.2) (Writes.input sZ)
    obtain ⟨hw, hcs⟩ := read_frame (s := sZ) (w := Sigma.fst) (r := fun a => List.ofFn a.2.1) hfr
    have hcl : Tests sZ (fun a => a.2.2.1) := hrep.head
    have hans : Writes sZ (fun a => List.ofFn a.2.2.2) := hrep.drop (Counts.constant sZ 1)
    obtain ⟨hr, hd, hh, hQ, hm⟩ := hparamW hw.length
    obtain ⟨hp1, hp2⟩ := Writes.blocks (n := fun a => sc a.1.length) (Counts.constant sZ p) hans
    have hr0 := firstTrueIdx_counts (Counts.constant sZ p)
      (fun (a : Z) (i : Fin p) => !(readPair (m := p) (n := sc a.1.length) a.2.2.2).1 i)
      (Tests.digit (f := fun z : Rows (fun _ : Z => p) => (readPair (m := p) (n := sc z.1.1.length) z.1.2.2.2).1)
        (hp1.row (fun _ : Z => p)) Sigma.snd (Counts.column sZ (fun _ : Z => p))).not
    have htape := (sampleVec_writer p hh hQ hr (hr.add (Counts.constant sZ 4))
      (fun a => a.2.1) hcs).2
    have hhp := hh.mul (Counts.constant sZ p)
    have hdhp := (hd.add (Counts.constant sZ 1)).mul hhp
    let rZ (a : Z) := r a.1.length
    have hsub1 := Writes.subrow (m := fun z : Rows rZ => r z.1.1.length)
      (hdhp.row rZ) (hp2.row rZ) Sigma.snd (Counts.column sZ rZ)
    let dr (z : Rows rZ) := d z.1.1.length + 1
    have hsub2 := Writes.subrow (m := fun z : Rows dr => d z.1.1.1.length + 1)
      ((hhp.row rZ).row dr) (hsub1.row dr) Sigma.snd (Counts.column (rowInput sZ rZ) dr)
    have hsamp := decodeFieldElem_writer p ((hh.row rZ).row dr)
      (fun z => readTable (readTable (readPair (m := p) (n := sc z.1.1.1.length) z.1.1.2.2.2).2 z.1.2) z.2) hsub2
    let dZ (a : Z) := d a.1.length + 1
    have hnodes := indexToCoeffs_writer p (hh.row dZ) (hQ.row dZ)
      ((Counts.column sZ dZ).add (Counts.constant (rowInput sZ dZ) 1))
    let lenZ (a : Z) := a.1.length
    have hhist : Writes (rowInput sZ lenZ)
        (fun z => encodeCoeffs p (bitCoeffs p (h z.1.1.length) (z.1.1.get z.2))) :=
      bitCoeffs_writer p (hh.row lenZ) (((hw.row lenZ).bit (Counts.column sZ lenZ)).same fun z => by
        simp [List.getElem?_eq_getElem z.2.isLt])
    have hvsc := verifySumCheck_writer p hh hQ hm (hcsW hw.length)
      (nodes := fun a j => selectNodes p (h a.1.length) (d a.1.length) j) hnodes
      hw.length hr
      (hist := fun a k => bitCoeffs p (h a.1.length) (a.1.get k)) hhist
      (tape := fun a => sampleVec p (h a.1.length) (r a.1.length) (t a.1.length) a.2.1) htape
      (samples := fun a i j => decodeFieldElem p
        (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
          (readPair (m := p) (n := sc a.1.length) a.2.2.2).2 i) j)) hsamp
      (scalarCoeffs_writer p hh hr0)
    exact ((hr0.lt (Counts.constant sZ p)).and
      ((hr0.equal (Counts.constant sZ 0)).not.beq hcl)).and hvsc |>.same fun a => by
        dsimp only [post]; congr 1
  refine ⟨⟨coins, slots, cap, query, post, hcoins, hslots, hqClock, hpClock, ?_, ?_, ?_, ?_⟩⟩
  · intro w; simp only [cap, eval_add, eval_X]; omega
  · intro w cs idx
    dsimp only [query]
    split
    · next h0 =>
      have := hBs w ⟨idx.val, h0⟩
      simp only [cap, eval_add]; omega
    · next h0 =>
      refine (hqLen _ _ _ _ _ _ _ _).trans ?_
      have hmono := nat_polynomial_eval_monotone Bq (show w.length + h w.length +
          (r w.length - ((finProdFinEquiv.symm (⟨idx.val - p, by have := idx.isLt; dsimp [slots] at this; omega⟩ : Fin (sc w.length))).1.val + 1)) +
          (w.length + (finProdFinEquiv.symm (⟨idx.val - p, by have := idx.isLt; dsimp [slots] at this; omega⟩ : Fin (sc w.length))).1.val + 1) ≤
          2 * w.length + 2 * Pr.eval w.length + Ph.eval w.length + 1 by
        have := hPr w.length; have := hPh w.length
        have := (finProdFinEquiv.symm (⟨idx.val - p, by have := idx.isLt; dsimp [slots] at this; omega⟩ : Fin (sc w.length))).1.isLt
        omega)
      simp only [cap, eval_add, eval_comp, eval_mul, eval_C, eval_X] at hmono ⊢; omega
  · intro w cs
    have hh0 : 0 < h w.length := hhPos _
    have : Fact (Irreducible (monicCand p (h w.length) (cm w.length))) := ⟨hcmIrr w.length⟩
    let : DecidableEq (Residue p (cm w.length)) := Classical.decEq _
    let e := Equiv.ofBijective (quotVal p (cm w.length))
      (quotVal_bijective p (cm w.length))
    have hread : readResidue (fun s : Fin p => (readPair (m := p) (n := sc w.length)
        (fun idx => characteristic (modLanguage p) (query w cs idx))).1 s) =
        some ⟨modCount p w, Nat.mod_lt _ hp.pos⟩ := by
      convert hshiftRec w using 2; funext s; simp [readPair, query]
    have hr0 : firstTrueIdx p (fun s => !(readPair (m := p) (n := sc w.length)
        (fun idx => characteristic (modLanguage p) (query w cs idx))).1 s) = modCount p w := by
      simpa [firstTrueIdx, readResidue] using congrArg (fun o : Option (Fin p) => (o.map Fin.val).getD p) hread
    have hQgt : d w.length + 1 < p ^ h w.length := by
      have := hhGt w.length
      dsimp only [d]; omega
    let provide (hs : List (Coeffs p (h w.length))) (rem : Nat) (j : Fin (d w.length + 1)) :=
      e.symm (SumCheck.partialSum (traceValue (csFam w.length))
        ((hs ++ [selectNodes p (h w.length) (d w.length) j]).map (quotVal p (cm w.length))) rem)
    have hsamp_eq (i : Fin (r w.length)) (j : Fin (d w.length + 1)) :
        decodeFieldElem p (readTable (readTable (readPair (m := p) (n := sc w.length)
          (fun idx => characteristic (modLanguage p) (query w cs idx))).2 i) j) =
        provide ((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)) ++
          (List.ofFn (sampleVec p (h w.length) (r w.length) (t w.length) cs)).take i.val)
          (r w.length - (i.val + 1)) j := by
      apply e.injective; rw [e.apply_symm_apply]
      have hrec := hqRec w.length (h w.length) hh0 (r w.length - (i.val + 1)) (w.length + i.val + 1)
        (cm w.length)
        (histAt w (sampleVec p (h w.length) (r w.length) (t w.length) cs) i j)
        (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
          (readPair (m := p) (n := sc w.length)
            (fun idx => characteristic (modLanguage p) (query w cs idx))).2 i) j)
        (fun c s => by
          dsimp only [AdaptiveSATBlocks.readTable, readPair, query]
          rw [dite_eq_right (by simp)]
          generalize_proofs pf1 pf2
          generalize hidx : (⟨_, pf1⟩ : Fin (sc w.length)) = idx0
          have heq : idx0 = finProdFinEquiv (i, finProdFinEquiv (j, finProdFinEquiv (c, s))) := by
            rw [← hidx]; ext; simp
          subst heq
          simp only [Equiv.symm_apply_apply]
          generalize hi' : (finProdFinEquiv.symm (finProdFinEquiv (i, finProdFinEquiv (j, finProdFinEquiv (c, s))))).1 = i'
          have : i' = i := by rw [← hi', Equiv.symm_apply_apply]
          subst this; rfl)
      change quotVal p _ _ = _
      rw [hrec]; congr 2; apply List.ext_getElem?; intro k
      rw [List.getElem?_ofFn, List.getElem?_append, List.getElem?_append, List.getElem?_take]
      by_cases hk1 : k < w.length
      · simp [histAt, hk1, show k < w.length + i.val + 1 by omega, show k < w.length + i.val by omega]
      · by_cases hk2 : k < w.length + i.val
        · simp [histAt, hk1, hk2, show k < w.length + i.val + 1 by omega,
            show k - w.length < i.val by omega, show k - w.length < r w.length by omega]
        · by_cases hk3 : k = w.length + i.val
          · subst hk3; simp [histAt]
          · have hnone : [selectNodes p (h w.length) (d w.length) j][k - (w.length + i.val)]? = none :=
              List.getElem?_eq_none (by simp; omega)
            simp [show ¬k < w.length + i.val + 1 by omega, show ¬k < w.length + i.val by omega, hnone]
    have hv := verifySumCheck_eq_passes p hh0 (cm w.length) (csFam w.length)
      (selectNodes p (h w.length) (d w.length)) provide (w.length + r w.length)
      (List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)) (by simp)
      (sampleVec p (h w.length) (r w.length) (t w.length) cs) (scalarCoeffs p (h w.length) (modCount p w))
    have hprov : (fun hs => sampleInterpolation (fun j => quotVal p (cm w.length) (selectNodes p (h w.length) (d w.length) j))
        (fun j => quotVal p (cm w.length) (provide (hs.map e.symm)
          ((w.length + r w.length) - (hs.length + 1)) j))) =
        fun hs => truthPolynomial (csFam w.length) hs
          (((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)).map (quotVal p (cm w.length))).length +
            r w.length - (hs.length + 1)) := by
      funext hs
      have hinj : Function.Injective (fun j => quotVal p (cm w.length) (selectNodes p (h w.length) (d w.length) j)) :=
        (quotVal_bijective p _).injective.comp (selectNodes_injective p hQgt)
      have hpt : (fun j => quotVal p (cm w.length) (provide (hs.map e.symm)
          (w.length + r w.length - (hs.length + 1)) j)) =
          fun j => (truthPolynomial (csFam w.length) hs
            (w.length + r w.length - (hs.length + 1))).eval
              (quotVal p (cm w.length) (selectNodes p (h w.length) (d w.length) j)) := by
        funext j
        change e (provide _ _ j) = _
        rw [e.apply_symm_apply, truth_polynomial_eval, List.map_append, List.map_singleton,
          List.map_map, show quotVal p _ ∘ e.symm = id from funext e.apply_symm_apply, List.map_id]
      rw [hpt, List.length_map, List.length_ofFn]
      exact sample_interpolation_exact _ hinj _ (truth_polynomial_degree _ _ _)
    have hclaim : quotVal p (cm w.length) (scalarCoeffs p (h w.length) (modCount p w)) =
        SumCheck.partialSum (traceValue (csFam w.length))
          ((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)).map
            (quotVal p (cm w.length))) (r w.length) := by
      have := residue_charP p (m := cm w.length)
      rw [List.map_ofFn, show quotVal p _ ∘ (fun k => bitCoeffs p _ (w.get k)) =
          bit ∘ w.get from funext fun _ => quotVal_bit p hh0 _ _, ← List.map_ofFn,
        partial_sum_cast_accepting_count, hcount w, quotVal_scalar p hh0]
      exact (CharP.cast_eq_mod (Residue p (cm w.length)) p (rawParityWitnessCount w)).symm
    dsimp only [post]
    rw [hr0, show (fun i j => decodeFieldElem p _) = _ from funext fun i => funext fun j => hsamp_eq i j,
      hv, hprov, hclaim, arithmetized_sum_check_complete]
    simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, characteristic]
    refine ⟨Nat.mod_lt _ hp.pos, Bool.eq_iff_iff.mpr ?_⟩
    exact ⟨fun h0 => @decide_eq_true (modLanguage p w) (Classical.propDecidable _)
        (@of_decide_eq_true (modCount p w ≠ 0) _ h0),
      fun h0 => @decide_eq_true (modCount p w ≠ 0) _
        (@of_decide_eq_true (modLanguage p w) (Classical.propDecidable _) h0)⟩
  · intro O w hne
    have hh0 : 0 < h w.length := hhPos _
    have : Fact (Irreducible (monicCand p (h w.length) (cm w.length))) := ⟨hcmIrr w.length⟩
    let : DecidableEq (Residue p (cm w.length)) := Classical.decEq _
    let e := Equiv.ofBijective (quotVal p (cm w.length))
      (quotVal_bijective p (cm w.length))
    let : Fintype (Residue p (cm w.length)) := Fintype.ofEquiv _ e
    let r0 := firstTrueIdx p (fun s => !O (shift w s))
    by_cases hgood : r0 < p ∧ decide (r0 ≠ 0) = O w
    · let prov (hs : List (Coeffs p (h w.length))) (rem : Nat) (j : Fin (d w.length + 1)) :
          Coeffs p (h w.length) :=
        decodeFieldElem p fun k =>
          let u3 := finProdFinEquiv.symm k
          O (q w.length (h w.length) rem (hs.length + 1) (cm w.length)
            (fun idx => if hidx : idx.val < hs.length then hs[idx.val]
              else selectNodes p (h w.length) (d w.length) j)
            u3.1 u3.2)
      let prover : List (Residue p (cm w.length)) → Polynomial (Residue p (cm w.length)) :=
        fun hs => sampleInterpolation (fun j => quotVal p _ (selectNodes p _ _ j))
          (fun j => quotVal p _ (prov (hs.map e.symm) (w.length + r w.length - (hs.length + 1)) j))
      have hwrong : quotVal p (cm w.length) (scalarCoeffs p (h w.length) r0) ≠
          SumCheck.partialSum (traceValue (csFam w.length))
            ((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)).map (quotVal p _)) (r w.length) := by
        have := residue_charP p (m := cm w.length)
        rw [List.map_ofFn, show quotVal p _ ∘ (fun k => bitCoeffs p _ (w.get k)) =
            bit ∘ w.get from funext fun _ => quotVal_bit p hh0 _ _, ← List.map_ofFn,
          partial_sum_cast_accepting_count, hcount w]
        conv_rhs => rw [CharP.cast_eq_mod (Residue p (cm w.length)) p,
          ← quotVal_scalar p hh0 (cm w.length) (rawParityWitnessCount w % p)]
        intro heq
        have hsc := (quotVal_bijective p _).injective heq
        have h0 := congrFun hsc ⟨0, hh0⟩
        simp only [scalarCoeffs, ↓reduceIte] at h0
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hgood.1,
          Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)] at hval
        exact hne (by
          rw [← hgood.2, hval]; apply Bool.eq_iff_iff.mpr
          simp only [characteristic, modLanguage, modCount, @decide_eq_true_eq]
          exact ⟨@decide_eq_true (modLanguage p w) (Classical.propDecidable _),
            @of_decide_eq_true (modLanguage p w) (Classical.propDecidable _)⟩)
      have hsub (cs : Transcript (coins w.length))
          (hp : post w cs (O w) (fun idx => O (query w cs idx)) = true) :
          verifySumCheck p (cm w.length) (csFam w.length)
            (selectNodes p (h w.length) (d w.length))
            (List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k))
            (sampleVec p (h w.length) (r w.length) (t w.length) cs)
            (fun i => prov ((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)) ++
              (List.ofFn (sampleVec p (h w.length) (r w.length) (t w.length) cs)).take i.val)
              (r w.length - (i.val + 1)))
            (scalarCoeffs p (h w.length) r0) = true := by
        have hv := (Bool.and_eq_true _ _).mp hp |>.2
        have hr0' : firstTrueIdx p (fun s => !(readPair (m := p) (n := sc w.length)
            (fun idx => O (query w cs idx))).1 s) = r0 := by
          congr 1; funext s; simp [readPair, query]
        rw [hr0'] at hv
        convert hv using 2
        funext i j
        dsimp only [prov]; congr 1; funext k
        dsimp only [AdaptiveSATBlocks.readTable, readPair, query]
        rw [dite_eq_right (by simp)]
        generalize_proofs pf1
        generalize hidx : (⟨_, pf1⟩ : Fin (sc w.length)) = idx0
        have hidxEq : idx0 = finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
          rw [← hidx]; ext; simp
        subst hidxEq
        have hqe : ∀ (r1 r2 l1 l2 : Nat) (_ : r1 = r2) (hl : l1 = l2)
            (f1 : Fin l1 → Coeffs p (h w.length)) (f2 : Fin l2 → Coeffs p (h w.length))
            (c1 c2 : Fin (h w.length)) (s1 s2 : Fin p),
            (∀ m : Fin l1, f1 m = f2 (Fin.cast hl m)) → c1 = c2 → s1 = s2 →
            O (q w.length (h w.length) r1 l1 (cm w.length) f1 c1 s1) =
            O (q w.length (h w.length) r2 l2 (cm w.length) f2 c2 s2) := by
          rintro r1 _ l1 _ rfl rfl f1 f2 c1 _ s1 _ hf rfl rfl; rw [show f1 = f2 from funext hf]
        refine (hqe _ _ _ _ (by simp) (by simp) _ _ _ _ _ _ (fun m => ?_) (by simp) (by simp)).symm
        dsimp only [Fin.val_cast]
        simp only [histAt, Equiv.symm_apply_apply]
        by_cases hm1 : m.val < w.length
        · have hm2 : m.val < ((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)) ++
              List.take i.val (List.ofFn (sampleVec p (h w.length) (r w.length) (t w.length) cs))).length := by
            simp; omega
          rw [dite_eq_left hm1, dite_eq_left hm2, List.getElem_append_left (by simp [hm1])]
          simp
        · by_cases hm2 : m.val < w.length + i.val
          · have hm3 : m.val < ((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)) ++
                List.take i.val (List.ofFn (sampleVec p (h w.length) (r w.length) (t w.length) cs))).length := by
              simp; omega
            rw [dite_eq_right hm1, dite_eq_left hm2, dite_eq_left hm3,
              List.getElem_append_right (by simp; omega)]
            simp
          · have hm3 : ¬m.val < ((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)) ++
                List.take i.val (List.ofFn (sampleVec p (h w.length) (r w.length) (t w.length) cs))).length := by
              simp; omega
            simp only [hm1, hm2, hm3, ↓reduceDIte]
      have hbad := sampleVec_bad_bound p (h w.length) (r w.length)
        (fun tape => verifySumCheck p (cm w.length) (csFam w.length)
          (selectNodes p (h w.length) (d w.length))
          (List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)) tape
          (fun i => prov ((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)) ++
            (List.ofFn tape).take i.val) (r w.length - (i.val + 1)))
          (scalarCoeffs p (h w.length) r0) = true)
      have hsnd := arithmetized_sum_check_sound (csFam w.length)
        ((List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)).map (quotVal p _))
        (r w.length) prover (quotVal p _ (scalarCoeffs p _ r0)) hwrong
      rw [sum_prior_eq_ratio] at hsnd
      let hist0 := List.ofFn fun k : Fin w.length => bitCoeffs p (h w.length) (w.get k)
      have htrEq : eventCount (Fin (r w.length) → Coeffs p (h w.length))
            (fun tape => verifySumCheck p (cm w.length) (csFam w.length)
              (selectNodes p (h w.length) (d w.length)) hist0 tape
              (fun i => prov (hist0 ++ (List.ofFn tape).take i.val) (r w.length - (i.val + 1)))
              (scalarCoeffs p (h w.length) r0) = true) =
          eventCount (Fin (r w.length) → Residue p (cm w.length))
            (fun tape => SumCheck.passes (traceValue (csFam w.length)) prover
              (degreeBound (csFam w.length)) (hist0.map (quotVal p (cm w.length)))
              tape (quotVal p (cm w.length) (scalarCoeffs p (h w.length) r0)) = true) :=
        eventCount_congr_equiv (Equiv.piCongrRight fun _ => e) fun tape => by
          rw [verifySumCheck_eq_passes p hh0 (cm w.length) (csFam w.length)
            (selectNodes p (h w.length) (d w.length)) prov (w.length + r w.length) hist0 (by simp [hist0]) tape]
          rfl
      have hcardEq : Fintype.card (Fin (r w.length) → Coeffs p (h w.length)) =
          Fintype.card (Fin (r w.length) → Residue p (cm w.length)) :=
        Fintype.card_congr (Equiv.piCongrRight fun _ => e)
      have hcardF : Fintype.card (Residue p (cm w.length)) = p ^ h w.length := by
        rw [Fintype.card_congr e.symm, Fintype.card_congr (indexEquiv p (h w.length)).symm, Fintype.card_fin]
      have hdiv16 : ((r w.length : ℝ) * d w.length) / Fintype.card (Residue p (cm w.length)) ≤ 1 / 16 := by
        rw [hcardF]
        have hpos : (0 : ℝ) < (p ^ h w.length : Nat) := by exact_mod_cast pow_pos hp.pos _
        rw [div_le_div_iff₀ hpos (by norm_num)]
        have hspec' := hhGt w.length
        exact_mod_cast (show r w.length * d w.length * 16 ≤ 1 * p ^ h w.length by
          dsimp only [d]; rw [Nat.one_mul, Nat.mul_comm, ← Nat.mul_assoc]; omega)
      have hmono : (eventCount (Transcript (coins w.length)) _ : ℝ) ≤
          (eventCount (Transcript (coins w.length)) (fun cs => _ = true) : ℝ) :=
        Nat.cast_le.mpr (eventCount_mono hsub)
      have hcPos : (0 : ℝ) < Fintype.card (Transcript (coins w.length)) := by exact_mod_cast Fintype.card_pos
      have htot : (eventCount (Transcript (coins w.length))
          (fun cs => post w cs (O w) (fun idx => O (query w cs idx)) = true) : ℝ) /
          Fintype.card (Transcript (coins w.length)) ≤ 1 / 4 := by
        have h1 := div_le_div_of_nonneg_right hmono hcPos.le
        rw [htrEq, hcardEq] at hbad
        linarith
      exact_mod_cast (show (4 : ℝ) * eventCount _ _ ≤ Fintype.card (Transcript (coins w.length)) by
        have := (div_le_iff₀ hcPos).mp htot; linarith)
    · have h0 : eventCount (Transcript (coins w.length))
          (fun cs => post w cs (O w) (fun idx => O (query w cs idx)) = true) = 0 := by
        rw [eventCount_card, Nat.card_eq_zero]
        left; refine ⟨fun ⟨cs, hcs⟩ => hgood ?_⟩
        dsimp only [post] at hcs
        have hr0' : firstTrueIdx p (fun s => !(readPair (m := p) (n := sc w.length)
            (fun idx => O (query w cs idx))).1 s) = r0 := by
          congr 1; funext s; simp [readPair, query]
        rw [hr0'] at hcs; simpa [Bool.and_eq_true, beq_iff_eq] using ((Bool.and_eq_true _ _).mp hcs).1
      simp [h0]

theorem modLanguage_oneBatchChecker (p : Nat) (hp : p.Prime) :
    Nonempty (OneBatchChecker (modLanguage p)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, Bq, hqW, hqLen, hqRec⟩ := modCoordQuery_exists p
  exact oneBatchChecker_of_family p parityConstraints parityTailWidth (checkWidth p) (checkModulus p)
    (fun hn => check_params_writer p hn) (fun hn => parity_constraints_writer hn)
    (fun n => fieldWidth_pos p (checkTarget n))
    (fun n => (Nat.le_succ _).trans (fieldWidth_spec hp (checkTarget n)).1)
    (fun n => (findModulus_spec p (fieldWidth_pos p (checkTarget n))).2.2.2)
    q Bq hqW hqLen hqRec parity_accepted_tail_eq

theorem oneBatchChecker_to_uniformCheckable {L : List Bool → Prop} (K : OneBatchChecker L) :
    UniformCheckable L := by
  obtain ⟨cp, hcp⟩ := unary_bound K.coinsClock
  let A := Σ w : List Bool, Transcript (cp.eval w.length)
  let sA (a : A) := beforeInput a.1 a.2
  obtain ⟨batchGen, hbatch⟩ : ∃ G : Generator, ∀ a : A,
      G.generate (sA a) = frameWords (List.ofFn fun i : Fin (1 + K.slots a.1.length) =>
        if _hi : i.val = 0 then a.1
        else K.query a.1 (padCoinPrefix (hcp a.1.length) a.2) ⟨i.val - 1, by omega⟩) := by
    obtain ⟨hw, hc⟩ := read_frame (s := sA) (w := Sigma.fst) (r := fun a => List.ofFn a.2) (Writes.input sA)
    have hcc := K.coinsClock.pull Sigma.fst hw
    have hcpref := prefix_writer hcc (fun a => hcp a.1.length) (fun a => a.2) hc
    have hsl := K.slotsClock.pull Sigma.fst hw
    let tot (a : A) := 1 + K.slots a.1.length
    have hrow : Writes (rowInput sA tot) (fun z =>
        if _hi : z.2.val = 0 then z.1.1
        else K.query z.1.1 (padCoinPrefix (hcp z.1.1.length) z.1.2)
          ⟨z.2.val - 1, by have := z.2.isLt; dsimp [tot] at this; omega⟩) := by
      refine Writes.decideCases ((Counts.column sA tot).equal (Counts.constant _ 0))
        (((hw.row tot).reindex Subtype.val).eq fun b => by simp [b.2]) ?_
      let B1 := {z : Rows tot // z.2.val ≠ 0}
      let s1 (b : B1) := rowInput sA tot b.1
      have hcol : Counts s1 (fun b => b.1.2.val) := (Counts.column sA tot).reindex Subtype.val
      have hw1 : Writes s1 (fun b => b.1.1.1) := (hw.row tot).reindex Subtype.val
      have hc1 : Writes s1 (fun b => List.ofFn (padCoinPrefix (hcp b.1.1.1.length) b.1.1.2)) :=
        (hcpref.row tot).reindex Subtype.val
      have hfr := hw1.pair hc1
      exact (K.queryClock.pull (fun b : B1 =>
          ⟨⟨b.1.1.1, padCoinPrefix (hcp b.1.1.1.length) b.1.1.2⟩,
            ⟨b.1.2.val - 1, by
              have hlt : b.1.2.val < 1 + K.slots b.1.1.1.length := b.1.2.isLt
              have hne := b.2; dsimp only; omega⟩⟩)
        ((hcol.sub (Counts.constant s1 1)).unary.append hfr)).eq fun b => by simp [b.2]
    exact MultiRoundSim.frameWords_writer ((Counts.constant sA 1).add hsl) _ hrow
  let P := Σ a : A, Bool × Transcript (K.slots a.1.length)
  let sP (z : P) := sA z.1 ++ (z.2.1 :: List.ofFn z.2.2)
  obtain ⟨postGen, hpost⟩ : ∃ G : Generator, ∀ z : P,
      G.generate (sP z) =
        if K.post z.1.1 (padCoinPrefix (hcp z.1.1.length) z.1.2) z.2.1 z.2.2 then [z.2.1] else [] := by
    have hsP_eq (z : P) : sP z = frame z.1.1 (List.ofFn z.1.2 ++ (z.2.1 :: List.ofFn z.2.2)) := by
      simp [sP, sA, beforeInput, frame, List.append_assoc]
    obtain ⟨hw, hrest⟩ := read_frame (s := sP) (w := fun z => z.1.1)
      (r := fun z => List.ofFn z.1.2 ++ (z.2.1 :: List.ofFn z.2.2))
      ((Writes.input sP).eq hsP_eq)
    have hcpC := hw.length.eval cp
    have hc : Writes sP (fun z => List.ofFn z.1.2) :=
      (hrest.take hcpC).eq fun _ => List.take_left' List.length_ofFn
    have hrep : Writes sP (fun z => z.2.1 :: List.ofFn z.2.2) :=
      (hrest.drop hcpC).eq fun _ => List.drop_left' List.length_ofFn
    have hcl : Tests sP (fun z => z.2.1) := hrep.head
    have hcc := K.coinsClock.pull (fun z : P => z.1.1) hw
    have hcpref := prefix_writer hcc (fun z => hcp z.1.1.length) (fun z => z.1.2) hc
    have hacc : Tests sP (fun z => K.post z.1.1 (padCoinPrefix (hcp z.1.1.length) z.1.2) z.2.1 z.2.2) :=
      tests_pull K.postClock (fun z : P => ⟨z.1.1, padCoinPrefix (hcp z.1.1.length) z.1.2, z.2.1, z.2.2⟩)
        ((hw.pair hcpref).pair hrep)
    exact Writes.branch hacc hcl (Writes.fixed sP [])
  let M : Machine := BitOracleAppendInput.machine (replyMachine batchGen)
    postGen.machine batchGen.inputBool rfl postGen.inputBool (Equiv.cast postGen.outputBool)
  let T_M := replyTime batchGen + postGen.clock.comp (X + generatorSize batchGen) +
    C 4 * X + C 2 * generatorSize batchGen + C 11
  refine ⟨M, cp, T_M.comp (C 2 * X + C 1 + cp), fun O w => ?_⟩
  let out (t : Transcript (cp.eval w.length)) : Option Bool :=
    if K.post w (padCoinPrefix (hcp w.length) t) (O w)
        (fun i => O (K.query w (padCoinPrefix (hcp w.length) t) i)) then some (O w) else none
  obtain ⟨_, htr, _⟩ := trace_replies batchGen O
  have rsize (bits : List Bool) : (repliesWith O batchGen bits).length ≤ (generatorSize batchGen).eval bits.length :=
    (frame_output_length O (batchGen.generate bits)).trans (BitMachineCompose.output_length (timedGenerator batchGen) bits)
  have hrun := BitOracleAppendInput.polynomial_append_input_trace (replyMachine batchGen) O
    (replyTime batchGen) (generatorSize batchGen) htr rsize batchGen.inputBool rfl rfl rfl
    (timedGenerator postGen) postGen.inputBool rfl
  refine ⟨out, fun t => ?_, fun t => by unfold out; split <;> simp, ?_, ?_⟩
  · obtain ⟨fin, tr, halt, hout⟩ := hrun (beforeInput w t)
    have hrep : repliesWith O batchGen (beforeInput w t) =
        O w :: List.ofFn (fun i => O (K.query w (padCoinPrefix (hcp w.length) t) i)) := by
      unfold repliesWith RawSATBatchOracleTM.frameOutput
      rw [show beforeInput w t = sA ⟨w, t⟩ from rfl, hbatch ⟨w, t⟩, read_frame_words]
      dsimp only
      rw [List.map_ofFn]
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ i => simp [Function.comp_def]
    have hval : postGen.generate (beforeInput w t ++ repliesWith O batchGen (beforeInput w t)) = (out t).toList := by
      rw [hrep]
      have := hpost ⟨⟨w, t⟩, O w, fun i => O (K.query w (padCoinPrefix (hcp w.length) t) i)⟩
      dsimp only [sP, sA] at this
      rw [this]; unfold out; split <;> rfl
    dsimp only at hout
    rw [hval] at hout
    have htm : T_M.eval (beforeInput w t).length ≤ (T_M.comp (C 2 * X + C 1 + cp)).eval w.length := by
      rw [eval_comp]; apply nat_polynomial_eval_monotone
      rw [before_input_length]; simp only [eval_add, eval_mul, eval_C, eval_X]; omega
    obtain ⟨n0, hn0, tr0⟩ := tr
    obtain ⟨run0⟩ := tr0.to_run
    exact ⟨fin, ⟨⟨⟨run0.steps, run0.evals_in_steps⟩, run0.steps_le_m.trans (hn0.trans htm)⟩⟩, halt, hout⟩
  · rintro rfl
    have h0 : eventCount (Transcript (cp.eval w.length))
        (fun t => out t ≠ some (characteristic L w)) = 0 := by
      rw [eventCount_card, Nat.card_eq_zero]
      left; exact ⟨fun ⟨t, ht⟩ => ht (by simp [out, K.complete])⟩
    simp [h0]
  · by_cases hne : O w ≠ characteristic L w
    · let e : Transcript (cp.eval w.length) ≃ Transcript (K.coins w.length) ×
          Transcript (cp.eval w.length - K.coins w.length) :=
        (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le (hcp w.length)).symm) (Equiv.refl Bool)).trans
          (Fin.appendEquiv (α := Bool) _ _).symm
      have hcnt : eventCount (Transcript (cp.eval w.length)) (fun t => out t = some (!characteristic L w)) =
          eventCount (Transcript (K.coins w.length))
            (fun u => K.post w u (O w) (fun i => O (K.query w u i)) = true) *
            Fintype.card (Transcript (cp.eval w.length - K.coins w.length)) := by
        rw [eventCount_congr_equiv e
          (Q := fun pr => K.post w pr.1 (O w) (fun i => O (K.query w pr.1 i)) = true ∧ True) (fun t => by
            have hp : padCoinPrefix (hcp w.length) t = (e t).1 := funext fun _ => rfl
            unfold out; rw [hp]
            have hbo : O w = !characteristic L w := by
              cases ho : O w <;> cases hc : characteristic L w <;> simp_all
            split
            · next h => exact ⟨fun _ => ⟨h, trivial⟩, fun _ => congrArg some hbo⟩
            · next h => simp [h])]
        exact (FixedModUniform.eventCount_prod_and
          (P := fun u : Transcript (K.coins w.length) => K.post w u (O w) (fun i => O (K.query w u i)) = true)
          (Q := fun _ : Transcript (cp.eval w.length - K.coins w.length) => True)).trans (by simp [eventCount])
      have hcard : Fintype.card (Transcript (cp.eval w.length)) =
          Fintype.card (Transcript (K.coins w.length)) *
            Fintype.card (Transcript (cp.eval w.length - K.coins w.length)) := by
        rw [Fintype.card_congr e, Fintype.card_prod]
      rw [hcnt, hcard]
      have hs := K.sound O w hne
      nlinarith
    · push Not at hne
      have h0 : eventCount (Transcript (cp.eval w.length))
          (fun t => out t = some (!characteristic L w)) = 0 := by
        rw [eventCount_card, Nat.card_eq_zero]
        left; exact ⟨fun ⟨t, ht⟩ => by
          unfold out at ht; rw [hne] at ht; split at ht <;> simp at ht⟩
      simp [h0]

theorem modLanguage_checkable (p : Nat) (hp : p.Prime) : UniformCheckable (modLanguage p) := by
  obtain ⟨K⟩ := modLanguage_oneBatchChecker p hp
  exact oneBatchChecker_to_uniformCheckable K

theorem modLanguage_self_reducible (p : Nat) (hp : p.Prime) :
    Nonempty (NonAdaptiveSelfReducible (modLanguage p)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, _, hqW, _, hqRec⟩ := modCoordQuery_exists p
  let d (n : Nat) := modDegree n
  let h (n : Nat) := lineWidth p n
  let r (n : Nat) := parityTailWidth n
  let t (n : Nat) := sampleTries n
  let coins (n : Nat) := n * (t n * sampleBits p (h n))
  let slots (n : Nat) := (d n + 1) * (h n * p)
  let query (n : Nat) (x : Transcript n) (cs : Transcript (coins n)) (idx : Fin (slots n)) : List Bool :=
    if sampleVecOk p (h n) n (t n) cs then
      let u1 := finProdFinEquiv.symm idx
      let u2 := finProdFinEquiv.symm u1.2
      let pt := affinePoint (lineModulus p n) x (selectNodes p (h n) (d n) u1.1)
        (sampleVec p (h n) n (t n) cs)
      q n (h n) (r n) n (lineModulus p n) pt u2.1 u2.2
    else []
  let output (n : Nat) (cs : Transcript (coins n)) (ans : Transcript (slots n)) : Bool :=
    if sampleVecOk p (h n) n (t n) cs then
      let vals (j : Fin (d n + 1)) := decodeFieldElem p (readTable ans j)
      !equalCoeffs (interpVal p (lineModulus p n) (selectNodes p (h n) (d n)) vals (zeroCoeffs p (h n)))
        (zeroCoeffs p (h n))
    else false
  have hcoins : Counts (id : List Bool → List Bool) (fun w => coins w.length) := by
    have hn := (Writes.input (id : List Bool → List Bool)).length
    obtain ⟨_, _, _, hQ, _⟩ := line_params_writer p hn
    exact hn.mul ((hn.add (Counts.constant _ 4)).mul hQ.clog)
  have hslots : Counts (id : List Bool → List Bool) (fun w => slots w.length) := by
    obtain ⟨_, hd, hh, _, _⟩ := line_params_writer p (Writes.input id).length
    exact (hd.add (Counts.constant _ 1)).mul (hh.mul (Counts.constant _ p))
  have hqClock : Writes
      (rowInput (fun a : Σ w : List Bool, Transcript (coins w.length) => frame a.1 (List.ofFn a.2))
        (fun a => slots a.1.length))
      (fun z => query z.1.1.length z.1.1.get z.1.2 z.2) := by
    let A0 := Rows (fun a : Σ w : List Bool, Transcript (coins w.length) => slots a.1.length)
    let s0 := rowInput (fun a : Σ w : List Bool, Transcript (coins w.length) => frame a.1 (List.ofFn a.2))
      (fun a => slots a.1.length)
    obtain ⟨hw, hcs⟩ := read_frame (s := s0) (w := fun z => z.1.1) (r := fun z => List.ofFn z.1.2)
      ((Writes.input _).row _)
    obtain ⟨hr, _, hh, hQ, hm⟩ := line_params_writer p hw.length
    obtain ⟨hok, hdir⟩ := sampleVec_writer p hh hQ hw.length (hw.length.add (Counts.constant s0 4))
      (fun z => z.1.2) hcs
    have hhp := hh.mul (Counts.constant s0 p)
    have hidx : Counts s0 (fun z : A0 => z.2.val) := Counts.column _ _
    have hu1i := hidx.div hhp
    have hu1r := hidx.mod hhp
    have hu2i := hu1r.div (Counts.constant s0 p)
    have hu2r := hu1r.mod (Counts.constant s0 p)
    have hnode := indexToCoeffs_writer p hh hQ (hu1i.add (Counts.constant s0 1))
    have hx : Writes s0 (fun z => List.ofFn z.1.1.get) := hw.eq fun z => (List.ofFn_get z.1.1).symm
    have hpt := affinePoint_writer p hh hw.length hm (fun z => z.1.1.get) hx hnode
      (fun z => sampleVec p (h z.1.1.length) z.1.1.length (t z.1.1.length) z.1.2) hdir
    let arg (z : A0) : CoordArg p :=
      let u1 := finProdFinEquiv.symm z.2
      let u2 := finProdFinEquiv.symm u1.2
      ⟨z.1.1.length, h z.1.1.length, r z.1.1.length, z.1.1.length, lineModulus p z.1.1.length,
        affinePoint (lineModulus p z.1.1.length) z.1.1.get (selectNodes p _ _ u1.1)
          (sampleVec p _ _ _ z.1.2), u2.1⟩
    have harg := encodeCoordArg_writer arg hw.length hh hr hw.length hu2i hm hpt
    have hyes := hqW.pull (fun z : A0 => ⟨arg z, (finProdFinEquiv.symm (finProdFinEquiv.symm z.2).2).2⟩)
      (hu2r.unary.append harg)
    exact Writes.branch hok hyes (Writes.fixed s0 [])
  have hoClock : Tests
      (fun a : Σ w : List Bool, Transcript (coins w.length) × Transcript (slots w.length) =>
        frame (frame a.1 (List.ofFn a.2.1)) (List.ofFn a.2.2))
      (fun a => output a.1.length a.2.1 a.2.2) := by
    let Z := Σ w : List Bool, Transcript (coins w.length) × Transcript (slots w.length)
    let sZ (a : Z) := frame (frame a.1 (List.ofFn a.2.1)) (List.ofFn a.2.2)
    obtain ⟨hfr, hans⟩ := read_frame (s := sZ) (w := fun a => frame a.1 (List.ofFn a.2.1))
      (r := fun a => List.ofFn a.2.2) (Writes.input sZ)
    obtain ⟨hw, hcs⟩ := read_frame (s := sZ) (w := Sigma.fst) (r := fun a => List.ofFn a.2.1) hfr
    obtain ⟨_, hd, hh, hQ, hm⟩ := line_params_writer p hw.length
    have hok := (sampleVec_writer p hh hQ hw.length (hw.length.add (Counts.constant sZ 4))
      (fun a => a.2.1) hcs).1
    let dZ (a : Z) := d a.1.length + 1
    let s1 := rowInput sZ dZ
    have hsub := Writes.subrow (m := fun z : Rows dZ => d z.1.1.length + 1)
      ((hh.mul (Counts.constant sZ p)).row dZ) (hans.row dZ) Sigma.snd (Counts.column sZ dZ)
    have hvals := decodeFieldElem_writer p (hh.row dZ)
      (fun z => readTable z.1.2.2 z.2) hsub
    have hnodes := indexToCoeffs_writer p (hh.row dZ) (hQ.row dZ)
      ((Counts.column sZ dZ).add (Counts.constant s1 1))
    have hint := interpVal_writer p hh hQ hd hm
      (nodes := fun a j => selectNodes p (h a.1.length) (d a.1.length) j) hnodes
      (samples := fun a j => decodeFieldElem p (AdaptiveSATBlocks.readTable a.2.2 j)) hvals
      (zeroCoeffs_writer p hh)
    exact hok.cond (equalCoeffs_tests p hint (zeroCoeffs_writer p hh)).not (Tests.fixed sZ false)
  refine ⟨⟨coins, slots, query, output, hcoins, hslots, hqClock, hoClock, ?_, ?_⟩⟩
  · intro n x y idx target
    have hh0 : 0 < h n := fieldWidth_pos p _
    have : Fact (Irreducible (monicCand p (h n) (lineModulus p n))) := ⟨(findModulus_spec p hh0).2.2.2⟩
    let u1 := finProdFinEquiv.symm idx
    let u2 := finProdFinEquiv.symm u1.2
    let e := Equiv.ofBijective (quotVal p (lineModulus p n)) (quotVal_bijective p (lineModulus p n))
    have hQgt : d n + 1 < p ^ h n := by
      have := (fieldWidth_spec hp (modDegree n + 2)).1
      dsimp [h, lineWidth, d] at this ⊢; omega
    have htnz : quotVal p (lineModulus p n) (selectNodes p (h n) (d n) u1.1) ≠ 0 := by
      intro hz; apply selectNodes_nonzero p hQgt u1.1
      exact (quotVal_bijective p _).injective (hz.trans (quotVal_zero p _).symm)
    have hsplit (z : Transcript n) :
        eventCount (Transcript (coins n)) (fun cs => query n z cs idx = target) =
        eventCount (Transcript (coins n)) (fun cs => sampleVecOk p (h n) n (t n) cs = false ∧ [] = target) +
        ∑ u : Fin n → Fin (p ^ h n),
          eventCount (Transcript (coins n)) (fun cs =>
            sampleVecOk p (h n) n (t n) cs = true ∧
            sampleVec p (h n) n (t n) cs = fun i => indexToCoeffs p (h n) (u i).val) *
          if q n (h n) (r n) n (lineModulus p n)
              (affinePoint (lineModulus p n) z (selectNodes p (h n) (d n) u1.1)
                (fun i => indexToCoeffs p (h n) (u i).val)) u2.1 u2.2 = target then 1 else 0 := by
      classical
      simp only [eventCount, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun cs _ => ?_
      dsimp only [query]
      by_cases hok : sampleVecOk p (h n) n (t n) cs = false
      · simp [hok]
      · have hokt : sampleVecOk p (h n) n (t n) cs = true := Bool.eq_true_of_not_eq_false hok
        have huniq (u : Fin n → Fin (p ^ h n)) :
            (sampleVec p (h n) n (t n) cs = fun i => indexToCoeffs p (h n) (u i).val) ↔
              u = fun i => (indexEquiv p (h n)).symm (sampleVec p (h n) n (t n) cs i) := by
          constructor
          · intro hu; funext i; apply (indexEquiv p (h n)).injective
            rw [Equiv.apply_symm_apply]; exact (congrFun hu i).symm
          · rintro rfl; funext i; exact ((indexEquiv p (h n)).apply_symm_apply _).symm
        simp only [hokt, ↓reduceIte, Bool.true_eq_false, false_and, Nat.zero_add, true_and, huniq]
        rw [Finset.sum_eq_single (fun i => (indexEquiv p (h n)).symm (sampleVec p (h n) n (t n) cs i))
          (fun _ _ hne => by simp [hne]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte, Nat.one_mul,
          show (fun i => indexToCoeffs p (h n) ((indexEquiv p (h n)).symm (sampleVec p (h n) n (t n) cs i)).val) =
            sampleVec p (h n) n (t n) cs from funext fun i => (indexEquiv p (h n)).apply_symm_apply _]
        rfl
    rw [hsplit x, hsplit y]; congr 1
    let zeroU : Fin n → Fin (p ^ h n) := fun _ => ⟨0, pow_pos hp.pos _⟩
    let : Fintype (Residue p (lineModulus p n)) := Fintype.ofEquiv _ e
    have hconst (z : Transcript n) :
        (∑ u : Fin n → Fin (p ^ h n),
          eventCount (Transcript (coins n)) (fun cs =>
            sampleVecOk p (h n) n (t n) cs = true ∧
            sampleVec p (h n) n (t n) cs = fun i => indexToCoeffs p (h n) (u i).val) *
          if q n (h n) (r n) n (lineModulus p n)
              (affinePoint (lineModulus p n) z (selectNodes p (h n) (d n) u1.1)
                (fun i => indexToCoeffs p (h n) (u i).val)) u2.1 u2.2 = target then 1 else 0) =
        eventCount (Transcript (coins n)) (fun cs =>
          sampleVecOk p (h n) n (t n) cs = true ∧
          sampleVec p (h n) n (t n) cs = fun i => indexToCoeffs p (h n) (zeroU i).val) *
        ∑ v : Fin n → Residue p (lineModulus p n),
          if q n (h n) (r n) n (lineModulus p n) (fun i => e.symm (v i)) u2.1 u2.2 = target then 1 else 0 := by
      rw [Finset.mul_sum]
      let bij : (Fin n → Fin (p ^ h n)) ≃ (Fin n → Residue p (lineModulus p n)) :=
        (Equiv.piCongrRight fun _ => (indexEquiv p (h n)).trans e).trans
          (AffineSamples.linePoint (fun i => bit (z i)) (quotVal p _ (selectNodes p (h n) (d n) u1.1)) htnz)
      refine Fintype.sum_equiv bij _ _ fun u => ?_
      rw [sampleVec_ok_uniform p (h n) n (t n) u zeroU]
      congr 1
      have haff : affinePoint (lineModulus p n) z (selectNodes p (h n) (d n) u1.1)
          (fun i => indexToCoeffs p (h n) (u i).val) = fun i => e.symm (bij u i) := by
        funext i; apply e.injective; rw [e.apply_symm_apply]
        exact quotVal_affinePoint p hh0 _ z _ _ i
      rw [haff]
    rw [hconst x, hconst y]
  · intro w
    have hh0 : 0 < h w.length := fieldWidth_pos p _
    have : Fact (Irreducible (monicCand p (h w.length) (lineModulus p w.length))) :=
      ⟨(findModulus_spec p hh0).2.2.2⟩
    have := residue_charP p (m := lineModulus p w.length)
    have hQgt : d w.length + 1 < p ^ h w.length := by
      have := (fieldWidth_spec hp (modDegree w.length + 2)).1
      dsimp [h, lineWidth, d] at this ⊢; omega
    have hsub (cs : Transcript (coins w.length))
        (hbad : output w.length cs (fun idx => characteristic (modLanguage p) (query w.length w.get cs idx)) ≠
          characteristic (modLanguage p) w) :
        sampleVecOk p (h w.length) w.length (t w.length) cs = false := by
      cases hok : sampleVecOk p (h w.length) w.length (t w.length) cs
      · rfl
      · exfalso; apply hbad
        let m := lineModulus p w.length
        let dir := sampleVec p (h w.length) w.length (t w.length) cs
        have hvals (j : Fin (d w.length + 1)) :
            quotVal p m (decodeFieldElem p (readTable
              (fun idx => characteristic (modLanguage p) (query w.length w.get cs idx)) j)) =
            inputValue (parityConstraints w.length) (r w.length)
              (fun i => bit (w.get i) + quotVal p m (selectNodes p (h w.length) (d w.length) j) *
                quotVal p m (dir i)) := by
          have hrec := hqRec w.length (h w.length) hh0 (r w.length) w.length m
            (affinePoint m w.get (selectNodes p (h w.length) (d w.length) j) dir)
            (AdaptiveSATBlocks.readTable (fun idx => characteristic (modLanguage p) (query w.length w.get cs idx)) j)
            (fun c s => by
              dsimp only [AdaptiveSATBlocks.readTable, query]
              simp only [hok, ↓reduceIte, Equiv.symm_apply_apply]; rfl)
          rw [hrec, inputValue, List.map_ofFn]
          congr 2; funext i; exact quotVal_affinePoint p hh0 m w.get _ dir i
        have hrec0 := affine_reconstruction_exact (Tape := Unit) (parityConstraints w.length) (r w.length)
          (fun j => quotVal p m (selectNodes p (h w.length) (d w.length) j))
          ((quotVal_bijective p m).injective.comp (selectNodes_injective p hQgt))
          (fun j _ _ => quotVal p m (decodeFieldElem p (readTable
            (fun idx => characteristic (modLanguage p) (query w.length w.get cs idx)) j)))
          (fun i => bit (w.get i)) (fun i => quotVal p m (dir i)) () hvals
        have hint : quotVal p m (interpVal p m (selectNodes p (h w.length) (d w.length))
            (fun j => decodeFieldElem p (readTable
              (fun idx => characteristic (modLanguage p) (query w.length w.get cs idx)) j))
            (zeroCoeffs p (h w.length))) = (rawParityWitnessCount w : Residue p m) := by
          rw [quotVal_interpVal p hh0, quotVal_zero]
          refine hrec0.trans ?_
          rw [inputValue, show (List.ofFn fun i => bit (R := Residue p m) (w.get i)) =
              (List.ofFn w.get).map bit by rw [List.map_ofFn]; rfl,
            partial_sum_cast_accepting_count, show r w.length = parityTailWidth w.length from rfl,
            parity_accepted_tail_eq]
        simp only [output, hok, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, equalCoeffs_iff, characteristic,
          @decide_eq_true_eq, modLanguage, modCount]
        constructor
        · intro hnz hz
          apply hnz; apply (quotVal_bijective p m).injective
          rw [hint, quotVal_zero, CharP.cast_eq_mod (Residue p m) p, hz, Nat.cast_zero]
        · intro hnz heq
          apply hnz
          have hzero := ((quotVal_zero p m).symm.trans ((congrArg (quotVal p m) heq).symm.trans hint)).symm
          rw [CharP.cast_eq_zero_iff (Residue p m) p] at hzero
          exact Nat.mod_eq_zero_of_dvd hzero
    have h16 := sampleVec_fail_bound p (h w.length) w.length
    have hm := eventCount_mono hsub
    dsimp only [coins, t] at hm ⊢
    omega

end NPOracle.FixedModField
