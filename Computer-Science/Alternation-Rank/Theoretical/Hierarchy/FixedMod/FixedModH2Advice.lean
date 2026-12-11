import Theoretical.Hierarchy.FixedMod.FixedModH2Model
import Theoretical.Hierarchy.FixedMod.FixedModUniformToda
import Theoretical.Hierarchy.FixedMod.FixedModFieldCheck
import Theoretical.Hierarchy.Advice.UniformAdviceSize
import Theoretical.Hierarchy.Advice.UniformPaddedBatch
import Theoretical.Hierarchy.Advice.UniformSATCertificates
import Theoretical.Machines.SAT.RawSATBatchRepeat
import Theoretical.Hierarchy.Toda.TodaDecode
import Theoretical.Hierarchy.Advice.AdviceTable
import Theoretical.Hierarchy.Advice.AdviceTests
import Theoretical.Hierarchy.Toda.TodaBatch
import Theoretical.Hierarchy.Advice.OracleAmplification
import Theoretical.Hierarchy.Advice.UniformParitySetup
import Theoretical.Hierarchy.Advice.RawParityFixedTopology
import Theoretical.Machines.BitOracle.BitEmit

open scoped BigOperators

namespace NPOracle.FixedModH2

open Polynomial (C X eval_add eval_mul eval_comp eval_C eval_X eval_one)
open BitEmit BitOracleTime RawSATBatch SATQueryCertificate AdaptiveSATBlocks
  BatchAdvice LocalArithmetization RawParityWitnessVerifierTM
  RawParityWitnessVerifierTM.UniformCheck TodaExistential.Timed
  TodaExistential.Timed.PaddedBatch BinaryResidue FixedModUniform FixedModField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  amplificationCopies adviceTapeCount lineWidth lineModulus
  PaddedBatch.slots PaddedBatch.width

private theorem row_lift {A : Type} {s : A → List Bool} {k : A → Nat}
    {f : A → Nat} {g : Rows f → List Bool}
    (hg : Writes (rowInput s f) g) :
    Writes (rowInput (rowInput s k) (fun z : Rows k => f z.1)) (fun u => g ⟨u.1.1, u.2⟩) := by
  let s1 := rowInput s k
  let f1 (z : Rows k) := f z.1
  exact hg.pull (fun u : Rows f1 => ⟨u.1.1, u.2⟩)
    ((Counts.column s1 f1).unary.append (((Writes.input s).row k).row f1))

/-! ### Small counting and decoding helpers -/

private theorem unary_lead {k : Nat} (b : Transcript k) :
    (indexOnes.apply false (List.ofFn b)).length = (Decode.unary k b).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, Decode.unary]
    cases e : b 0 with
    | false => exact congrArg List.length (first_ones 0 (List.ofFn (Fin.tail b)))
    | true => exact congrArg Nat.succ (ih (Fin.tail b))

private theorem parity_accepted_tail_eq (w : List Bool) :
    acceptedTailCount (parityConstraints w.length) (List.ofFn w.get) (parityTailWidth w.length) =
      rawParityWitnessCount w := by
  unfold parityConstraints parityTailWidth
  exact parity_gate_boolean_witness_count w

private theorem countBits_le {n : Nat} (b : Fin n → Bool) : countBits b ≤ n := by
  rw [countBits, List.sum_ofFn]
  calc
    (∑ i : Fin n, if b i then (1 : Nat) else 0) ≤ ∑ _ : Fin n, (1 : Nat) :=
      Finset.sum_le_sum fun i _ => by cases b i <;> decide
    _ = n := by simp

private theorem countBits_eq_sum {n : Nat} (b : Fin n → Bool) :
    countBits b = ∑ i : Fin n, if b i = true then 1 else 0 := by
  rw [countBits, List.sum_ofFn]

private theorem eventCount_exists_le_sum {α ι : Type} [Fintype α] [Fintype ι] (P : ι → α → Prop) :
    eventCount α (fun x => ∃ i, P i x) ≤ ∑ i, eventCount α (P i) := by
  unfold eventCount
  let : DecidableEq α := Classical.decEq α
  let : DecidablePred (fun x : α => ∃ i, P i x) := fun _ => Classical.propDecidable _
  let : ∀ i, DecidablePred (P i) := fun _ _ => Classical.propDecidable _
  refine (Finset.card_le_card fun x hx => ?_).trans Finset.card_biUnion_le
  rcases (@Finset.mem_filter α (fun x => ∃ i, P i x) (fun _ => Classical.propDecidable _) Finset.univ x).mp hx |>.2 with ⟨i, hi⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    (@Finset.mem_filter α (P i) (fun _ => Classical.propDecidable _) Finset.univ x).mpr
      ⟨Finset.mem_univ x, hi⟩⟩

theorem decodeDir_onto (p : Nat) [Fact p.Prime] (n : Nat) : Function.Surjective (decodeDir p n) :=
  Decode.rows_onto n (decodeCoeffs_surjective p (lineWidth p n))

theorem decodeSample_onto (p : Nat) [Fact p.Prime] (A : PolynomialSATBatchDecision) (cap : Polynomial Nat) (n : Nat) :
    Function.Surjective (decodeSample p A cap n) :=
  Decode.pair_onto (decodeDir_onto p n) (Decode.rows_onto _ (Decode.bits_onto _))

theorem decodeRow_onto (p : Nat) [Fact p.Prime] (A : PolynomialSATBatchDecision) (cap : Polynomial Nat) (n : Nat) :
    Function.Surjective (decodeRow p A cap n) :=
  Decode.pair_onto (Decode.rows_onto _ (decodeSample_onto p A cap n)) (Decode.unary_onto _)

theorem decodeEvidence_onto (p : Nat) (A : PolynomialSATBatchDecision) (cap : Polynomial Nat) (n : Nat) :
    Function.Surjective (decodeEvidence p A cap n) := by
  rintro ⟨mask, assign⟩
  obtain ⟨b1, hb1⟩ := Decode.rows_onto (modTrials p A cap n) (Decode.bits_onto (modPositions p A cap n)) mask
  obtain ⟨b2, hb2⟩ := Decode.rows_onto (modMaskBits p A cap n) (Decode.bits_onto (width A (cap.eval n)))
    (fun s => assign (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)
  refine ⟨Fin.addCases b1 b2, Prod.ext ?_ ?_⟩
  · funext j
    have hj := congrFun hb1 j
    dsimp only [decodeEvidence, readPair, Decode.rows, Decode.bits, id_eq] at hj ⊢
    exact (by congr 1; funext i; exact Fin.addCases_left i : readTable (fun i => Fin.addCases b1 b2 (Fin.castAdd _ i)) j = readTable b1 j).trans hj
  · funext j k
    have hjk := congrFun hb2 (finProdFinEquiv (j, k))
    simpa [decodeEvidence, readPair, Decode.rows, Decode.bits] using hjk

private theorem generator_output_le (G : Generator) (w : List Bool) :
    (G.generate w).length ≤ (generatorSize G).eval w.length :=
  BitMachineCompose.output_length (timedGenerator G) w

/-! ### Two-sided advice for `modLanguage p` from `InBPPNPBatch (modLanguage p)` -/

private theorem two_sided_advice_of_family (p : Nat) [Fact p.Prime]
    (csFam : Nat → List Constraint) (r : Nat → Nat) (h : Nat → Nat)
    (lm : ∀ n, Coeffs p (h n))
    (hparamW : ∀ {A : Type} {s : A → List Bool} {n : A → Nat}, Counts s n →
      Counts s (fun a => r (n a)) ∧
      Counts s (fun a => degreeBound (csFam (n a))) ∧
      Counts s (fun a => h (n a)) ∧
      Counts s (fun a => p ^ h (n a)) ∧
      Writes s (fun a => encodeCoeffs p (lm (n a))))
    (hhPos : ∀ n, 0 < h n)
    (hhGt : ∀ n, degreeBound (csFam n) + 1 < p ^ h n)
    (hlmIrr : ∀ n, Irreducible (monicCand p (h n) (lm n)))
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
      acceptedTailCount (csFam w.length) (List.ofFn w.get) (r w.length) = rawParityWitnessCount w)
    (hbat : InBPPNPBatch (modLanguage p)) : TwoSidedAdvice (modLanguage p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨A, hA⟩ := batch_np_iff_sat.mp hbat
  obtain ⟨Ph, hPh⟩ := unary_bound
    (hparamW (Writes.input (id : List Bool → List Bool)).length).2.2.1
  obtain ⟨Pr, hPr⟩ := unary_bound
    (hparamW (Writes.input (id : List Bool → List Bool)).length).1
  let cap : Polynomial Nat := Bq.comp (C 2 * X + Ph + Pr)
  let d (n : Nat) := degreeBound (csFam n)
  let bud (n : Nat) := 100 * (d n + 1) * (h n * p)
  let half (n : Nat) := amplificationCopies (bud n)
  let cop (n : Nat) := 2 * half n
  let seeds (n : Nat) := A.coins.eval (cap.eval n)
  let sBlk (n : Nat) := cop n * slots A (cap.eval n)
  let cBlk (n : Nat) := h n * p * sBlk n
  let posN (n : Nat) := (d n + 1) * cBlk n
  let trN (n : Nat) := adviceTapeCount n (posN n)
  let dirB (n : Nat) := n * (h n * dBits p)
  let sampB (n : Nat) := dirB n + cop n * seeds n
  let rowB (n : Nat) := trN n * sampB n + trN n * posN n
  let maskB (n : Nat) := trN n * posN n
  let asgB (n : Nat) := maskB n * width A (cap.eval n)
  let evB (n : Nat) := maskB n + asgB n
  let dirT (n : Nat) := Fin n → Coeffs p (h n)
  let randT (n : Nat) := Fin (cop n) → Transcript (seeds n)
  let decDir (n : Nat) (bs : Transcript (dirB n)) : dirT n :=
    fun i => decodeCoeffs p (h n) (readTable bs i)
  let decSamp (n : Nat) (bs : Transcript (sampB n)) : dirT n × randT n :=
    let pr := readPair bs; (decDir n pr.1, fun i => readTable pr.2 i)
  let decRow (n : Nat) (bs : Transcript (rowB n)) :
      (Fin (trN n) → dirT n × randT n) × Fin (trN n * posN n + 1) :=
    let pr := readPair bs; (fun j => decSamp n (readTable pr.1 j), Decode.unary _ pr.2)
  let decEv (n : Nat) (bs : Transcript (evB n)) :
      (Fin (trN n) → Transcript (posN n)) ×
        (Fin (trN n) → Fin (posN n) → Transcript (width A (cap.eval n))) :=
    let pr := readPair bs
    (fun j => readTable pr.1 j, fun j k => readTable pr.2 (finProdFinEquiv (j, k)))
  have hrowOnto (n : Nat) : Function.Surjective (decRow n) :=
    Decode.pair_onto (Decode.rows_onto _ (Decode.pair_onto
      (Decode.rows_onto n (decodeCoeffs_surjective p (h n)))
      (Decode.rows_onto _ (Decode.bits_onto _)))) (Decode.unary_onto _)
  have hevOnto (n : Nat) : Function.Surjective (decEv n) := by
    rintro ⟨mask, assign⟩
    obtain ⟨b1, hb1⟩ := Decode.rows_onto (trN n) (Decode.bits_onto (posN n)) mask
    obtain ⟨b2, hb2⟩ := Decode.rows_onto (maskB n) (Decode.bits_onto (width A (cap.eval n)))
      (fun s => assign (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)
    refine ⟨Fin.addCases b1 b2, Prod.ext ?_ ?_⟩
    · funext j
      have hj := congrFun hb1 j
      dsimp only [decEv, readPair, Decode.rows, Decode.bits, id_eq] at hj ⊢
      exact (by congr 1; funext i; exact Fin.addCases_left i :
        readTable (fun i => Fin.addCases b1 b2 (Fin.castAdd _ i)) j = readTable b1 j).trans hj
    · funext j k
      have hjk := congrFun hb2 (finProdFinEquiv (j, k))
      simpa [decEv, readPair, Decode.rows, Decode.bits] using hjk
  let ptAt (n : Nat) (x : Transcript n) (dir : dirT n) (j : Fin (d n + 1)) :
      Fin n → Coeffs p (h n) :=
    affinePoint (lm n) x (selectNodes p (h n) (d n) j) dir
  let modQ (n : Nat) (pt : Fin n → Coeffs p (h n)) (csIdx : Fin (h n * p)) :
      List Bool :=
    let cs := finProdFinEquiv.symm csIdx
    q n (h n) (r n) n (lm n) pt cs.1 cs.2
  have hmodQLen (n : Nat) (pt : Fin n → Coeffs p (h n)) (csIdx : Fin (h n * p)) :
      (modQ n pt csIdx).length ≤ cap.eval n := by
    refine (hqLen _ _ _ _ _ _ _ _).trans ?_
    dsimp only [cap]; rw [eval_comp]; apply nat_polynomial_eval_monotone
    have := hPh n; have := hPr n
    simp only [eval_add, eval_mul, eval_C, eval_X]; omega
  let queryAt (n : Nat) (x : Transcript n) (sample : dirT n × randT n)
      (pos : Fin (posN n)) : List Bool :=
    let u1 := finProdFinEquiv.symm pos
    let u2 := finProdFinEquiv.symm u1.2
    let u3 := finProdFinEquiv.symm u2.2
    PaddedBatch.query A (cap.eval n) (modQ n (ptAt n x sample.1 u1.1) u2.1) (sample.2 u3.1) u3.2
  let respAt (n : Nat) (x : Transcript n) (sample : dirT n × randT n)
      (ans : Transcript (posN n)) : Bool :=
    let vals (j : Fin (d n + 1)) : Coeffs p (h n) :=
      let blk : Transcript (cBlk n) := readTable ans j
      decodeFieldElem p fun csIdx =>
        let sblk : Transcript (sBlk n) := readTable blk csIdx
        let w := modQ n (ptAt n x sample.1 j) csIdx
        decide (half n < countBits fun copy =>
          (simulator A (cap.eval n)).output w (sample.2 copy) (readTable sblk copy))
    !equalCoeffs (interpVal p (lm n) (selectNodes p (h n) (d n)) vals
      (zeroCoeffs p (h n))) (zeroCoeffs p (h n))
  let test (n : Nat) (x : Transcript n) (a : Transcript (rowB n)) (b : Bool)
      (y : Transcript (evB n)) : Bool :=
    let row := decRow n a
    let ev := decEv n y
    checkSATCertificates
      (fun i pos => paddedCircuit (width A (cap.eval n)) (queryAt n x (row.1 i) pos))
      (fun i ans => respAt n x (row.1 i) ans)
      row.2.val b ev.1 ev.2
  have sizes : ∀ {X : Type} {s : X → List Bool} {n : X → Nat}, Counts s n →
      Counts s (fun z => r (n z)) ∧
      Counts s (fun z => d (n z)) ∧
      Counts s (fun z => h (n z)) ∧
      Counts s (fun z => p ^ h (n z)) ∧
      Writes s (fun z => encodeCoeffs p (lm (n z))) ∧
      Counts s (fun z => half (n z)) ∧
      Counts s (fun z => cop (n z)) ∧
      Counts s (fun z => seeds (n z)) ∧
      Counts s (fun z => slots A (cap.eval (n z))) ∧
      Counts s (fun z => sBlk (n z)) ∧
      Counts s (fun z => cBlk (n z)) ∧
      Counts s (fun z => posN (n z)) ∧
      Counts s (fun z => trN (n z)) ∧
      Counts s (fun z => dirB (n z)) ∧
      Counts s (fun z => sampB (n z)) ∧
      Counts s (fun z => maskB (n z)) ∧
      Counts s (fun z => width A (cap.eval (n z))) := by
    intro X s n hn
    obtain ⟨hr, hd, hh, hQ, hm⟩ := hparamW hn
    have hhp := hh.mul (Counts.constant s p)
    have hd1 := hd.add (Counts.constant s 1)
    have hbud := ((Counts.constant s 100).mul hd1).mul hhp
    have hhalf : Counts s (fun z => half (n z)) :=
      ((Counts.constant s 8).mul hbud).same fun _ => by
        dsimp only [half]; unfold amplificationCopies; rfl
    have hcop := (Counts.constant s 2).mul hhalf
    have hcap := hn.eval cap
    have hsd := hcap.eval A.coins
    have hsl := slots_writer A hcap
    have hsb := hcop.mul hsl
    have hcb := hhp.mul hsb
    have hpos := hd1.mul hcb
    have htr : Counts s (fun z => trN (n z)) :=
      (((Counts.constant s 4800).mul (hn.add (Counts.constant s 1))).mul (hpos.mul hpos)).same fun _ => by
        dsimp only [trN]; unfold adviceTapeCount; rw [pow_two]
    have hdb := hn.mul (hh.mul (Counts.constant s (dBits p)))
    have hsmb := hdb.add (hcop.mul hsd)
    have hmb := htr.mul hpos
    exact ⟨hr, hd, hh, hQ, hm, hhalf, hcop, hsd, hsl, hsb, hcb, hpos, htr, hdb, hsmb, hmb, width_writer A hcap⟩
  have hmodQ_writer : ∀ {X : Type} {s : X → List Bool} {n : X → Nat}
      (hn : Counts s n) (pt : ∀ z, Fin (n z) → Coeffs p (h (n z)))
      (hpt : Writes (rowInput s n) (fun u => encodeCoeffs p (pt u.1 u.2)))
      (csIdx : ∀ z, Fin (h (n z) * p)) (hcs : Counts s (fun z => (csIdx z).val)),
      Writes s (fun z => modQ (n z) (pt z) (csIdx z)) := by
    intro X s n hn pt hpt csIdx hcs
    obtain ⟨hr, _, hh, _, hm⟩ := hparamW hn
    have hci := hcs.div (Counts.constant s p)
    have hri := hcs.mod (Counts.constant s p)
    let arg (z : X) : CoordArg p :=
      ⟨n z, h (n z), r (n z), n z, lm (n z), pt z,
        (finProdFinEquiv.symm (csIdx z)).1⟩
    have harg := encodeCoordArg_writer arg hn hh hr hn hci hm hpt
    exact hqW.pull (fun z => ⟨arg z, (finProdFinEquiv.symm (csIdx z)).2⟩) (hri.unary.append harg)
  have hdir_writer : ∀ {X : Type} {s : X → List Bool} {n : X → Nat}
      (hn : Counts s n) (bs : ∀ z, Transcript (dirB (n z)))
      (hbs : Writes s (fun z => List.ofFn (bs z))),
      Writes (rowInput s n) (fun u => encodeCoeffs p (decDir (n u.1) (bs u.1) u.2)) := by
    intro X s n hn bs hbs
    obtain ⟨_, _, hh, _, _⟩ := hparamW hn
    have hsub := Writes.subrow (m := fun u : Rows n => n u.1)
      ((hh.mul (Counts.constant s (dBits p))).row n) (hbs.row n) Sigma.snd (Counts.column s n)
    exact decodeCoeffs_writer p (hh.row n) (fun u => readTable (bs u.1) u.2) hsub
  refine advice_of_tests test (fun {X s n} hn => ?_) (fun {X s n} x a b y hn hx ha hb hy => ?_) (fun n => ?_)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, htr, _, hsmb, hmb, hwd⟩ := sizes hn
    exact ⟨(htr.mul hsmb).add hmb, hmb.add (hmb.mul hwd)⟩
  · obtain ⟨hr, hd, hh, hQ, hm, hhalf, hcop, hsd, hsl, hsb, hcb, hpos, htr, hdb, hsmb, hmb, hwd⟩ := sizes hn
    obtain ⟨hrows, hthrBits⟩ := Writes.blocks (n := fun z => trN (n z) * posN (n z))
      (htr.mul hsmb) ha
    have hthr : Counts s (fun z => (decRow (n z) (a z)).2.val) :=
      hthrBits.ones.same fun z => unary_lead (readPair (a z)).2
    obtain ⟨hmask, hassign⟩ := Writes.blocks (n := fun z => asgB (n z)) hmb hy
    let tFn (z : X) := trN (n z)
    let posFn (z : X) := posN (n z)
    let tpFn (z : X) := tFn z * posFn z
    let sTP := rowInput s tpFn
    have hmaskBit : Tests sTP (fun z =>
        (decEv (n z.1) (y z.1)).1 (finProdFinEquiv.symm z.2).1
          (finProdFinEquiv.symm z.2).2) :=
      (Tests.digit (f := fun z : Rows tpFn => (readPair (m := maskB (n z.1))
          (n := asgB (n z.1)) (y z.1)).1)
        (hmask.row tpFn) Sigma.snd (Counts.column s tpFn)).same fun z => by
          dsimp only [decEv, readTable]
          exact congrArg (readPair (y z.1)).1 (finProdFinEquiv.apply_symm_apply z.2).symm
    have hcheck : Tests sTP (fun z =>
        let ij := finProdFinEquiv.symm z.2
        (paddedCircuit (width A (cap.eval (n z.1)))
          (queryAt (n z.1) (x z.1) ((decRow (n z.1) (a z.1)).1 ij.1) ij.2)).eval
          ((decEv (n z.1) (y z.1)).2 ij.1 ij.2)) := by
      have hidx := Counts.column s tpFn
      have hi := hidx.div (hpos.row tpFn)
      have hpIdx := hidx.mod (hpos.row tpFn)
      have hsamp := Writes.subrow (m := fun z : Rows tpFn => tFn z.1) (hsmb.row tpFn) (hrows.row tpFn)
        (fun z => (finProdFinEquiv.symm z.2).1) hi
      obtain ⟨hdirB, hrandB⟩ := Writes.blocks
        (n := fun z : Rows tpFn => cop (n z.1) * seeds (n z.1))
        (hdb.row tpFn) hsamp
      have hu1i := hpIdx.div (hcb.row tpFn)
      have hu1r := hpIdx.mod (hcb.row tpFn)
      have hu2i := hu1r.div (hsb.row tpFn)
      have hu2r := hu1r.mod (hsb.row tpFn)
      have hu3i := hu2r.div (hsl.row tpFn)
      have hu3r := hu2r.mod (hsl.row tpFn)
      have hnode := indexToCoeffs_writer p (hh.row tpFn) (hQ.row tpFn)
        (hu1i.add (Counts.constant sTP 1))
      have hdirC := hdir_writer (hn.row tpFn)
        (fun z => (readPair (readTable (readPair (a z.1)).1 (finProdFinEquiv.symm z.2).1)).1) hdirB
      have hpt := affinePoint_writer p (hh.row tpFn) (hn.row tpFn) (hm.row tpFn)
        (fun z => x z.1) (hx.row tpFn) hnode
        (fun z => decDir (n z.1) (readPair (readTable (readPair (a z.1)).1 (finProdFinEquiv.symm z.2).1)).1)
        hdirC
      have hmq := hmodQ_writer (hn.row tpFn)
        (fun z => affinePoint (lm (n z.1)) (x z.1)
          (indexToCoeffs p (h (n z.1))
            ((finProdFinEquiv.symm (finProdFinEquiv.symm z.2).2).1.val + 1))
          (decDir (n z.1) (readPair (readTable (readPair (a z.1)).1 (finProdFinEquiv.symm z.2).1)).1))
        hpt
        (fun z => (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm z.2).2).2).1) hu2i
      have hseed := Writes.subrow (m := fun z : Rows tpFn => cop (n z.1))
        (hsd.row tpFn) hrandB
        (fun z => (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm z.2).2).2).2).1)
        hu3i
      have hsq := PaddedBatch.query_writer A ((hn.row tpFn).eval cap) hmq _ hseed
        (fun z => (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm z.2).2).2).2).2)
        hu3r
      have hass := Writes.subrow (m := fun z : Rows tpFn => tpFn z.1) (hwd.row tpFn)
        (hassign.row tpFn) Sigma.snd hidx
      exact (SATPorts.padded_writer hsq _ hass fun z =>
        PaddedBatch.query_bound A _ _ (hmodQLen _ _ _) _ _).same fun z => by
          dsimp only [decRow, decSamp, decEv, queryAt, ptAt, selectNodes]
          congr 1; exact congrArg (readTable (readPair (y z.1)).2) (finProdFinEquiv.apply_symm_apply z.2).symm
    have hvote : Tests (rowInput s tFn) (fun z =>
        respAt (n z.1) (x z.1) ((decRow (n z.1) (a z.1)).1 z.2)
          ((decEv (n z.1) (y z.1)).1 z.2)) := by
      let A1 := Rows tFn
      let s1 := rowInput s tFn
      have hn1 : Counts s1 (fun z : A1 => n z.1) := hn.row tFn
      have hh1 : Counts s1 (fun z : A1 => h (n z.1)) := hh.row tFn
      have hQ1 : Counts s1 (fun z : A1 => p ^ h (n z.1)) := hQ.row tFn
      have hd1C : Counts s1 (fun z : A1 => d (n z.1)) := hd.row tFn
      have hm1 : Writes s1 (fun z : A1 => encodeCoeffs p (lm (n z.1))) := hm.row tFn
      have hsamp := Writes.subrow (m := fun z : A1 => tFn z.1) (hsmb.row tFn) (hrows.row tFn)
        Sigma.snd (Counts.column s tFn)
      obtain ⟨hdirB, hrandB⟩ := Writes.blocks
        (n := fun z : A1 => cop (n z.1) * seeds (n z.1)) (hdb.row tFn) hsamp
      have hmask1 := Writes.subrow (m := fun z : A1 => tFn z.1) (hpos.row tFn) (hmask.row tFn)
        Sigma.snd (Counts.column s tFn)
      have hdirC := hdir_writer hn1
        (fun z : A1 => (readPair (m := dirB (n z.1))
          (n := cop (n z.1) * seeds (n z.1))
          (readTable (readPair (m := trN (n z.1) * sampB (n z.1))
            (n := trN (n z.1) * posN (n z.1)) (a z.1)).1 z.2)).1) hdirB
      let d1Fn (z : A1) := d (n z.1) + 1
      let A2 := Rows d1Fn
      let s2 := rowInput s1 d1Fn
      have hnodes := indexToCoeffs_writer p (hh1.row d1Fn) (hQ1.row d1Fn)
        ((Counts.column s1 d1Fn).add (Counts.constant s2 1))
      have hpt := affinePoint_writer p (hh1.row d1Fn) (hn1.row d1Fn) (hm1.row d1Fn)
        (fun z : A2 => x z.1.1) ((hx.row tFn).row d1Fn) hnodes
        (fun z : A2 => decDir (n z.1.1) (readPair (readTable (readPair (a z.1.1)).1 z.1.2)).1)
        (row_lift (k := d1Fn) hdirC)
      have hblk := Writes.subrow (m := fun z : A2 => d1Fn z.1) ((hcb.row tFn).row d1Fn)
        (hmask1.row d1Fn) Sigma.snd (Counts.column s1 d1Fn)
      let hpFn (z : A2) := h (n z.1.1) * p
      let A3 := Rows hpFn
      let s3 := rowInput s2 hpFn
      have hpt3 := row_lift (k := hpFn) hpt
      have hmq3 := hmodQ_writer ((hn1.row d1Fn).row hpFn)
        (fun z : A3 => affinePoint (lm (n z.1.1.1)) (x z.1.1.1)
          (indexToCoeffs p (h (n z.1.1.1)) (z.1.2.val + 1))
          (decDir (n z.1.1.1) (readPair (readTable (readPair (a z.1.1.1)).1 z.1.1.2)).1))
        hpt3 Sigma.snd (Counts.column s2 hpFn)
      have hsblk := Writes.subrow (m := fun z : A3 => hpFn z.1)
        (((hsb.row tFn).row d1Fn).row hpFn) (hblk.row hpFn) Sigma.snd (Counts.column s2 hpFn)
      let copFn (z : A3) := cop (n z.1.1.1)
      let A4 := Rows copFn
      have hseed4 := Writes.subrow (m := fun z : A4 => copFn z.1)
        ((((hsd.row tFn).row d1Fn).row hpFn).row copFn)
        (((hrandB.row d1Fn).row hpFn).row copFn) Sigma.snd (Counts.column s3 copFn)
      have hbit4 := Writes.subrow (m := fun z : A4 => copFn z.1)
        ((((hsl.row tFn).row d1Fn).row hpFn).row copFn)
        (hsblk.row copFn) Sigma.snd (Counts.column s3 copFn)
      have hsim4 := PaddedBatch.simulator_writer A
        ((((hn1.row d1Fn).row hpFn).row copFn).eval cap) (hmq3.row copFn) _ hseed4 _ hbit4
      let bit4Fn (z : A3) (copy : Fin (copFn z)) : Bool :=
        (simulator A (cap.eval (n z.1.1.1))).output
          (modQ (n z.1.1.1) (affinePoint (lm (n z.1.1.1)) (x z.1.1.1)
            (indexToCoeffs p (h (n z.1.1.1)) (z.1.2.val + 1))
            (decDir (n z.1.1.1) (readPair (readTable (readPair (a z.1.1.1)).1 z.1.1.2)).1)) z.2)
          (readTable (readPair (readTable (readPair (a z.1.1.1)).1 z.1.1.2)).2 copy)
          (readTable (readTable (readTable (readTable (readPair (y z.1.1.1)).1 z.1.1.2) z.1.2) z.2) copy)
      have hcnt3 := Counts.bits (((hcop.row tFn).row d1Fn).row hpFn) bit4Fn hsim4
      have hbit3 := (((hhalf.row tFn).row d1Fn).row hpFn).lt hcnt3
      have hdec2 := decodeFieldElem_writer p (hh1.row d1Fn)
        (fun (z : A2) (csIdx : Fin (hpFn z)) =>
          decide (half (n z.1.1) < countBits (bit4Fn ⟨z, csIdx⟩)))
        (Writes.digits ((hh1.row d1Fn).mul (Counts.constant s2 p))
          (fun (z : A2) (csIdx : Fin (hpFn z)) =>
            decide (half (n z.1.1) < countBits (bit4Fn ⟨z, csIdx⟩))) hbit3)
      have hint := interpVal_writer p hh1 hQ1 hd1C hm1
        (nodes := fun z j => selectNodes p (h (n z.1)) (d (n z.1)) j) hnodes
        (samples := fun z j => decodeFieldElem p fun csIdx =>
          decide (half (n z.1) < countBits fun copy =>
            (simulator A (cap.eval (n z.1))).output
              (modQ (n z.1) (ptAt (n z.1) (x z.1)
                ((decRow (n z.1) (a z.1)).1 z.2).1 j) csIdx)
              (((decRow (n z.1) (a z.1)).1 z.2).2 copy)
              (readTable (readTable (readTable ((decEv (n z.1) (y z.1)).1 z.2) j) csIdx) copy)))
        hdec2 (zeroCoeffs_writer p hh1)
      exact (equalCoeffs_tests p hint (zeroCoeffs_writer p hh1)).not
    exact BatchAdvice.certificates_writer htr hpos hthr hb _ _ _ _ hmaskBit hcheck hvote
  · have hh0 : 0 < h n := hhPos n
    let m := lm n
    have : Fact (Irreducible (monicCand p (h n) m)) := ⟨hlmIrr n⟩
    have := residue_charP p (m := m)
    let F := Residue p m
    let e : Coeffs p (h n) ≃ F := Equiv.ofBijective (quotVal p m) (quotVal_bijective p m)
    let : Fintype F := Fintype.ofEquiv _ e
    let eDir : dirT n ≃ (Fin n → F) := Equiv.piCongrRight fun _ => e
    let embed (x : Transcript n) : Fin n → F := fun i => bit (x i)
    have hQgt : d n + 1 < p ^ h n := hhGt n
    let nodes (j : Fin (d n + 1)) : F := e (selectNodes p (h n) (d n) j)
    have hnodes : Function.Injective nodes := e.injective.comp (selectNodes_injective p hQgt)
    have hnonzero (j : Fin (d n + 1)) : nodes j ≠ 0 := fun hz =>
      selectNodes_nonzero p hQgt j (e.injective (hz.trans (quotVal_zero p m).symm))
    let sim := (simulator A (cap.eval n)).repeat (half n)
    let queriesAff (_ : Fin (d n + 1)) (u : Fin n → F) (tape : randT n)
        (pos : Fin (cBlk n)) : BooleanCircuit (width A (cap.eval n)) :=
      let u2 := finProdFinEquiv.symm pos
      (sim.typed (width A (cap.eval n))).query (modQ n (fun i => e.symm (u i)) u2.1) tape u2.2
    let respondAff (_ : Fin (d n + 1)) (u : Fin n → F) (tape : randT n)
        (ans : Fin (cBlk n) → Bool) : F :=
      e (decodeFieldElem p fun csIdx =>
        (sim.typed (width A (cap.eval n))).output (modQ n (fun i => e.symm (u i)) csIdx) tape
          (readTable ans csIdx))
    let readBit (v : F) : Bool := !equalCoeffs (e.symm v) (zeroCoeffs p (h n))
    have hhpPos : 0 < h n * p := Nat.mul_pos hh0 hp.pos
    have hbudPos : 0 < bud n := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hhpPos
    have hqPos : 0 < cBlk n :=
      Nat.mul_pos hhpPos (Nat.mul_pos (Nat.mul_pos (by decide) (by
        dsimp only [half]; unfold amplificationCopies; exact Nat.mul_pos (by decide) hbudPos))
        (by unfold PaddedBatch.slots; omega))
    let cardT := Fintype.card (randT n)
    let errs := cardT / (100 * (d n + 1))
    have herror (j : Fin (d n + 1)) (u : Fin n → F) :
        eventCount (randT n) (fun tape =>
          respondAff j u tape (fun pos => circuitSATBit (queriesAff j u tape pos)) ≠
            inputValue (csFam n) (r n) u) ≤ errs := by
      let pt : Fin n → Coeffs p (h n) := fun i => e.symm (u i)
      have hsub (tape : randT n)
          (hbad : respondAff j u tape (fun pos => circuitSATBit (queriesAff j u tape pos)) ≠
            inputValue (csFam n) (r n) u) :
          ∃ csIdx : Fin (h n * p),
            sim.output (modQ n pt csIdx) tape
              (fun s => answerBit (sim.query (modQ n pt csIdx) tape s)) ≠
              characteristic (modLanguage p) (modQ n pt csIdx) := by
        by_contra hall; push Not at hall; apply hbad
        have hrec := hqRec n (h n) hh0 (r n) n m pt
          (fun csIdx => (sim.typed (width A (cap.eval n))).output (modQ n pt csIdx) tape
            (fun s => circuitSATBit ((sim.typed (width A (cap.eval n))).query (modQ n pt csIdx) tape s)))
          (fun c s => by
            let csIdx := finProdFinEquiv (c, s)
            rw [typed_batch_output sim (width A (cap.eval n)) _ _ (fun k =>
              PaddedBatch.query_bound A _ _ (hmodQLen n pt csIdx) _ _)]
            exact (hall csIdx).trans (by dsimp only [modQ, csIdx, m]; simp))
        refine Eq.trans (by
          dsimp only [respondAff]; apply congrArg e; apply congrArg (decodeFieldElem p); funext csIdx
          congr 1; funext s; dsimp only [readTable, queriesAff]; simp only [Equiv.symm_apply_apply]; rfl) (hrec.trans ?_)
        rw [inputValue, List.map_ofFn]; congr 2; funext i; exact e.apply_symm_apply (u i)
      refine (eventCount_mono hsub).trans ((eventCount_exists_le_sum _).trans ?_)
      have heach (csIdx : Fin (h n * p)) :
          eventCount (randT n) (fun tape =>
            sim.output (modQ n pt csIdx) tape
              (fun s => answerBit (sim.query (modQ n pt csIdx) tape s)) ≠
              characteristic (modLanguage p) (modQ n pt csIdx)) ≤ cardT / bud n :=
        repeat_output_budget (simulator A (cap.eval n)) (modQ n pt csIdx)
          (characteristic (modLanguage p) (modQ n pt csIdx)) (bud n) hbudPos answerBit
          (PaddedBatch.error A (cap.eval n) 3 hA _ (hmodQLen n pt csIdx))
      refine (Finset.sum_le_sum fun i _ => heach i).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.succ_pos _))).mpr ?_
      have hmul : h n * p * (cardT / bud n) * (100 * (d n + 1)) =
          bud n * (cardT / bud n) := by dsimp only [bud]; ring
      rw [hmul]; exact Nat.mul_div_le cardT _
    obtain ⟨tapes, thr, hcert⟩ := BatchAdvice.affine_batch_sat_certificate (Input := Transcript n)
      (F := F) (Tape := randT n) n (cBlk n) hqPos
      (by simp) (csFam n) (r n) embed nodes hnodes hnonzero
      queriesAff respondAff readBit errs herror (Nat.mul_div_le cardT _)
    have hthrLe : thr < trN n * posN n + 1 := by
      let x0 : Transcript n := fun _ => false
      obtain ⟨mk, asg, hok⟩ := (hcert x0 (readBit (inputValue (csFam n) (r n) (embed x0)))).mpr rfl
      simp only [checkSATCertificates, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact Nat.lt_succ_of_le (hok.1.2.trans (countBits_le _))
    let rawTapes (i : Fin (trN n)) : dirT n × randT n :=
      (eDir.symm (tapes i).1, (tapes i).2)
    obtain ⟨a, ha⟩ := hrowOnto n (rawTapes, ⟨thr, hthrLe⟩)
    refine ⟨a, fun x b => ?_⟩
    have hptEq (dir : dirT n) (j : Fin (d n + 1)) :
        (fun i => e.symm (embed x i + nodes j * eDir dir i)) = ptAt n x dir j := by
      funext i; apply e.injective; rw [e.apply_symm_apply]
      exact (quotVal_affinePoint p hh0 m x _ dir i).symm
    have hqEq (i : Fin (trN n)) (pos : Fin (posN n)) :
        paddedCircuit (width A (cap.eval n)) (queryAt n x (rawTapes i) pos) =
          affineBatchQueries nodes queriesAff (embed x) (tapes i) pos := by
      have hdir : eDir (rawTapes i).1 = (tapes i).1 := eDir.apply_symm_apply _
      dsimp only [affineBatchQueries, queriesAff, queryAt, RawSimulator.typed, RawSimulator.repeat, sim]
      rw [← hdir, hptEq]; rfl
    have hoEq (i : Fin (trN n)) (ans : Transcript (posN n)) :
        respAt n x (rawTapes i) ans =
          affineBatchOut nodes respondAff readBit (embed x) (tapes i) ans := by
      have hdir : eDir (rawTapes i).1 = (tapes i).1 := eDir.apply_symm_apply _
      dsimp only [respAt, affineBatchOut, readBit, recoverFromLine]
      congr 2; apply e.injective; rw [e.apply_symm_apply]
      change quotVal p m _ = _
      rw [quotVal_interpVal p hh0, quotVal_zero]
      congr 2; funext j; dsimp only [respondAff, RawSimulator.typed, RawSimulator.repeat, sim]
      rw [← hdir, hptEq]; rfl
    have htruth : readBit (inputValue (csFam n) (r n) (embed x)) =
        characteristic (modLanguage p) (List.ofFn x) := by
      have hval : inputValue (csFam n) (r n) (embed x) =
          (rawParityWitnessCount (List.ofFn x) : F) := by
        rw [inputValue, show List.ofFn (embed x) = (List.ofFn x).map bit by rw [List.map_ofFn]; rfl,
          partial_sum_cast_accepting_count,
          show List.ofFn x = List.ofFn (List.ofFn x).get from (List.ofFn_get _).symm]
        have hl : (List.ofFn x).length = n := List.length_ofFn
        simpa [hl] using congrArg (Nat.cast (R := F)) (hcount (List.ofFn x))
      apply Bool.eq_iff_iff.mpr
      dsimp only [readBit]
      rw [hval, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, equalCoeffs_iff, characteristic,
        @decide_eq_true_eq, modLanguage, modCount]
      constructor
      · intro hnz hz; apply hnz; apply e.injective
        rw [e.apply_symm_apply, show e (zeroCoeffs p (h n)) = 0 from quotVal_zero p m,
          CharP.cast_eq_mod F p, hz, Nat.cast_zero]
      · intro hnz heq; apply hnz
        have hz : ((rawParityWitnessCount (List.ofFn x) : Nat) : F) = 0 := by
          rw [← e.apply_symm_apply ((rawParityWitnessCount (List.ofFn x) : Nat) : F), heq]; exact quotVal_zero p m
        rw [CharP.cast_eq_zero_iff F p] at hz
        exact Nat.mod_eq_zero_of_dvd hz
    rw [← htruth, ← hcert x b]
    rw [show (fun y => test n x a b y = true) = fun y =>
        checkSATCertificates (fun i => affineBatchQueries nodes queriesAff (embed x) (tapes i))
          (fun i => affineBatchOut nodes respondAff readBit (embed x) (tapes i))
          thr b (decEv n y).1 (decEv n y).2 = true from funext fun y => by
      dsimp only [test]; rw [ha]
      rw [show (fun i pos => paddedCircuit (width A (cap.eval n)) (queryAt n x (rawTapes i) pos)) =
          fun i => affineBatchQueries nodes queriesAff (embed x) (tapes i) from funext fun i => funext fun pos => hqEq i pos,
        show (fun i ans => respAt n x (rawTapes i) ans) =
          fun i => affineBatchOut nodes respondAff readBit (embed x) (tapes i) from funext fun i => funext fun ans => hoEq i ans]]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨_, _, hy⟩
    · rintro ⟨mk, asg, hok⟩
      obtain ⟨y, hy⟩ := hevOnto n (mk, asg)
      exact ⟨y, by simpa [hy] using hok⟩

theorem fixed_mod_two_sided_advice (p : Nat) (hp : p.Prime)
    (h : InBPPNPBatch (modLanguage p)) : TwoSidedAdvice (modLanguage p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, Bq, hqW, hqLen, hqRec⟩ := modCoordQuery_exists p
  have hhPos (n : Nat) : 0 < lineWidth p n := by unfold lineWidth; exact fieldWidth_pos p _
  exact two_sided_advice_of_family p parityConstraints parityTailWidth (lineWidth p) (lineModulus p)
    (fun hn => line_params_writer p hn) hhPos
    (fun n => by unfold lineWidth; have := (fieldWidth_spec hp (modDegree n + 2)).1; dsimp only [modDegree] at this ⊢; omega)
    (fun n => by unfold lineModulus; exact (findModulus_spec p (hhPos n)).2.2.2)
    q Bq hqW hqLen hqRec parity_accepted_tail_eq h

/-! ### Adleman transfer of `TwoSidedAdvice` along a `RandomReduction` -/

theorem two_sided_advice_of_random_reduction {L O : List Bool → Prop}
    (hR : RandomQuery.RandomReduction L O) (hO : TwoSidedAdvice O) : TwoSidedAdvice L := by
  obtain ⟨F, coins, hF⟩ := hR
  obtain ⟨P, hP⟩ := AdviceTable.obtain_table hO
  let cap : Polynomial Nat := (generatorSize F).comp (C 2 * X + C 1 + coins)
  have hlen (w : List Bool) (t : Transcript (coins.eval w.length)) :
      (F.generate (beforeInput w t)).length ≤ cap.eval w.length := by
    refine (generator_output_le F _).trans ?_
    dsimp only [cap]; rw [eval_comp]; apply nat_polynomial_eval_monotone
    rw [before_input_length]; simp only [eval_add, eval_mul, eval_C, eval_X]; omega
  let test (n : Nat) (x : Transcript n) (a : Transcript (randRowBits P coins cap n)) (b : Bool)
      (y : Transcript (randProofBits P cap n)) : Bool :=
    let pr := readPair (m := randCopies n * coins.eval n) (n := P.length (cap.eval n)) a
    let okCopy (i : Fin (randCopies n)) : Bool :=
      let ti : Transcript (coins.eval n) := readTable pr.1 i
      let ep := readPair (m := 1) (n := P.proofSize.eval (cap.eval n)) (readTable y i)
      P.check (cap.eval n) pr.2 (F.generate (beforeInput (List.ofFn x) ti)) (ep.1 0) ep.2
    let vote (i : Fin (randCopies n)) : Bool :=
      (readPair (m := 1) (n := P.proofSize.eval (cap.eval n)) (readTable y i)).1 0
    (List.ofFn okCopy).all id && (decide (randHalf n < countBits vote) == b)
  refine advice_of_tests test (fun {X s n} hn => ?_) (fun {X s n} x a b y hn hx ha hb hy => ?_) (fun n => ?_)
  · have hhalf := (Counts.constant _ 8).mul (hn.add (Counts.constant _ 2))
    have hcop := (Counts.constant _ 2).mul hhalf
    have hcap := hn.eval cap
    have hpl := (hcap.add (Counts.constant _ 1)).mul (hcap.eval P.advice)
    have hps := hcap.eval P.proofSize
    exact ⟨(hcop.mul (hn.eval coins)).add hpl, hcop.mul ((Counts.constant _ 1).add hps)⟩
  · have hhalf := (Counts.constant _ 8).mul (hn.add (Counts.constant _ 2))
    have hcop := (Counts.constant _ 2).mul hhalf
    have hcn := hn.eval coins
    have hcap := hn.eval cap
    have hpl : Counts _ (fun z => P.length (cap.eval (n z))) :=
      (hcap.add (Counts.constant _ 1)).mul (hcap.eval P.advice)
    have hps := hcap.eval P.proofSize
    have hp1 := (Counts.constant _ 1).add hps
    obtain ⟨hts, htab⟩ := Writes.blocks (n := fun z => P.length (cap.eval (n z))) (hcop.mul hcn) ha
    let cFn z := randCopies (n z)
    let A1 := Rows cFn
    let s1 := rowInput s cFn
    have hti := Writes.subrow (m := fun z : A1 => cFn z.1) (hcn.row cFn) (hts.row cFn)
      Sigma.snd (Counts.column _ cFn)
    have hyi := Writes.subrow (m := fun z : A1 => cFn z.1) (hp1.row cFn) (hy.row cFn)
      Sigma.snd (Counts.column _ cFn)
    obtain ⟨hbi, hpi⟩ := Writes.blocks (n := fun z : A1 => P.proofSize.eval (cap.eval (n z.1)))
      (Counts.constant s1 1) hyi
    have hbit : Tests s1 (fun z : A1 =>
        (readPair (m := 1) (n := P.proofSize.eval (cap.eval (n z.1))) (readTable (y z.1) z.2)).1 0) :=
      Tests.digit hbi (fun _ => 0) (Counts.constant s1 0)
    have hq : Writes s1 (fun z : A1 => F.generate (beforeInput (List.ofFn (x z.1))
        (readTable (readPair (m := randCopies (n z.1) * coins.eval (n z.1))
          (n := P.length (cap.eval (n z.1))) (a z.1)).1 z.2))) :=
      ((hx.row cFn).pair hti).map (g := F.generate) ⟨F, rfl⟩
    have hok := P.check_writer (hcap.row cFn) _ (htab.row cFn) hq hbit _ hpi
    have hcnt := Counts.bits hcop (fun z (i : Fin (cFn z)) =>
        (readPair (m := 1) (n := P.proofSize.eval (cap.eval (n z))) (readTable (y z) i)).1 0) hbit
    exact (Tests.allBits hcop (fun z (i : Fin (cFn z)) =>
        P.check (cap.eval (n z)) (readPair (a z)).2
          (F.generate (beforeInput (List.ofFn (x z)) (readTable (readPair (a z)).1 i)))
          ((readPair (m := 1) (n := P.proofSize.eval (cap.eval (n z))) (readTable (y z) i)).1 0)
          (readPair (m := 1) (n := P.proofSize.eval (cap.eval (n z))) (readTable (y z) i)).2)
      hok).and ((hhalf.lt hcnt).beq hb) |>.same fun z => by
      simp [test, countBits, List.sum_ofFn]
  · obtain ⟨tab, htab⟩ := P.exists_exact hP (cap.eval n)
    let Ω := Transcript (coins.eval n)
    let k := randHalf n
    let bad (x : Transcript n) (t : Ω) : Prop :=
      characteristic O (F.generate (beforeInput (List.ofFn x) t)) ≠ characteristic L (List.ofFn x)
    let badMaj (x : Transcript n) (ts : Fin (2 * k) → Ω) : Prop :=
      k ≤ repetitionErrors (bad x) ts
    have h8 : ((8 : ℝ) / 9) ^ 8 ≤ 1 / 2 := by norm_num
    have hpow : ((8 : ℝ) / 9) ^ k ≤ (1 / 2 : ℝ) ^ (n + 2) := by
      dsimp only [k, randHalf]; rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) h8 _
    have heach (x : Transcript n) :
        2 ^ (n + 2) * eventCount (Fin (2 * k) → Ω) (badMaj x) ≤ Fintype.card (Fin (2 * k) → Ω) := by
      have hx : 3 * eventCount Ω (bad x) ≤ Fintype.card Ω := by
        have hfx := hF (List.ofFn x)
        rw [List.length_ofFn] at hfx
        exact hfx
      have him := (independent_majority_failure (bad x) k hx).trans
        (mul_le_mul_of_nonneg_right hpow (by positivity))
      have hc : (Fintype.card Ω : ℝ) ^ (2 * k) = Fintype.card (Fin (2 * k) → Ω) := by
        simp
      rw [hc, one_div, inv_pow] at him
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
      have hmul : (2 : ℝ) ^ (n + 2) * (eventCount (Fin (2 * k) → Ω) (badMaj x) : ℝ) ≤
          Fintype.card (Fin (2 * k) → Ω) := by
        nlinarith [mul_inv_cancel₀ hp2.ne']
      exact_mod_cast hmul
    have hall : eventCount (Fin (2 * k) → Ω) (fun ts => ∃ x : Transcript n, badMaj x ts) <
        Fintype.card (Fin (2 * k) → Ω) := by
      have hsum := (eventCount_exists_le_sum badMaj).trans (Finset.sum_le_sum fun x _ => le_rfl)
      have hmul : 2 ^ (n + 2) * eventCount (Fin (2 * k) → Ω) (fun ts => ∃ x, badMaj x ts) ≤
          2 ^ n * Fintype.card (Fin (2 * k) → Ω) := by
        calc
          _ ≤ 2 ^ (n + 2) * ∑ x : Transcript n, eventCount (Fin (2 * k) → Ω) (badMaj x) :=
            Nat.mul_le_mul_left _ hsum
          _ = ∑ x : Transcript n, 2 ^ (n + 2) * eventCount (Fin (2 * k) → Ω) (badMaj x) :=
            Finset.mul_sum _ _ _
          _ ≤ ∑ _ : Transcript n, Fintype.card (Fin (2 * k) → Ω) := Finset.sum_le_sum fun x _ => heach x
          _ = 2 ^ n * Fintype.card (Fin (2 * k) → Ω) := by simp
      have hpos : 0 < 2 ^ (n + 2) := pow_pos (by decide) _
      have hcpos : 0 < Fintype.card (Fin (2 * k) → Ω) := Fintype.card_pos
      have hlt : 2 ^ n < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
      nlinarith
    obtain ⟨ts, hts⟩ : ∃ ts : Fin (2 * k) → Ω, ∀ x, ¬badMaj x ts := by
      by_contra hnone; push Not at hnone
      have heq : eventCount (Fin (2 * k) → Ω) (fun ts => ∃ x, badMaj x ts) =
          Fintype.card (Fin (2 * k) → Ω) := by
        unfold eventCount
        rw [@Finset.filter_true_of_mem _ (fun ts => ∃ x, badMaj x ts)
          (fun _ => Classical.propDecidable _) Finset.univ (fun ts _ => hnone ts), Finset.card_univ]
      omega
    obtain ⟨tsFlat, htsFlat⟩ := Decode.rows_onto (randCopies n) (Decode.bits_onto (coins.eval n)) ts
    let a : Transcript (randRowBits P coins cap n) := Fin.addCases tsFlat tab
    refine ⟨a, fun x b => ?_⟩
    have hmaj : decide (k < countBits fun i =>
        characteristic O (F.generate (beforeInput (List.ofFn x) (ts i)))) =
        characteristic L (List.ofFn x) := by
      by_contra hne; apply hts x
      let v (i : Fin (2 * k)) := characteristic O (F.generate (beforeInput (List.ofFn x) (ts i)))
      have hcb : countBits v = repetitionErrors (fun t => characteristic O (F.generate (beforeInput (List.ofFn x) t)) = true) ts := by
        rw [countBits_eq_sum]; unfold repetitionErrors
        refine Finset.sum_congr rfl fun i _ => by by_cases hvi : v i = true <;> simp [indicator, v, hvi]
      cases hL : characteristic L (List.ofFn x) with
      | false =>
        rw [hL] at hne
        have hlt : k < countBits v := of_decide_eq_true (Bool.eq_true_of_ne_false hne)
        have : bad x = fun t => characteristic O (F.generate (beforeInput (List.ofFn x) t)) = true :=
          funext fun t => propext (by simp [bad, hL])
        dsimp only [badMaj]; rw [this, ← hcb]; exact hlt.le
      | true =>
        rw [hL] at hne
        have hle : countBits v ≤ k := Nat.le_of_not_gt (of_decide_eq_false (Bool.eq_false_of_ne_true hne))
        have htot : countBits v + repetitionErrors (bad x) ts = 2 * k := by
          rw [hcb, repetitionErrors, repetitionErrors, ← Finset.sum_add_distrib]
          calc
            (∑ i : Fin (2 * k), _) = ∑ _ : Fin (2 * k), (1 : Nat) :=
              Finset.sum_congr rfl fun i _ => by
                by_cases hv : v i = true <;> simp [indicator, bad, hL, v, hv]
            _ = 2 * k := by simp
        dsimp only [badMaj]; omega
    have hpr : readPair (m := randCopies n * coins.eval n) (n := P.length (cap.eval n)) a = (tsFlat, tab) := by
      simp [a, readPair]
    have hrt (i : Fin (randCopies n)) : readTable tsFlat i = ts i := congrFun htsFlat i
    have hfit (i : Fin (randCopies n)) : (F.generate (beforeInput (List.ofFn x) (ts i))).length ≤ cap.eval n := by
      refine (generator_output_le F _).trans ?_
      dsimp only [cap]; rw [eval_comp]; apply nat_polynomial_eval_monotone
      rw [before_input_length, List.length_ofFn]; simp only [eval_add, eval_mul, eval_C, eval_X]; omega
    constructor
    · rintro ⟨y, hy⟩
      simp only [test, hpr, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, id_eq,
        forall_exists_index, forall_apply_eq_imp_iff, beq_iff_eq] at hy
      have hv : (fun i => (readPair (m := 1) (n := P.proofSize.eval (cap.eval n)) (readTable y i)).1 0) =
          fun i => characteristic O (F.generate (beforeInput (List.ofFn x) (ts i))) := funext fun i => by
        have hi := hy.1 i; rw [hrt i] at hi
        exact (htab _ (hfit i) _).mp ⟨_, hi⟩
      rw [hv] at hy; exact hy.2.symm.trans hmaj
    · rintro rfl
      choose pi hpi using fun i : Fin (randCopies n) =>
        (htab _ (hfit i) (characteristic O (F.generate (beforeInput (List.ofFn x) (ts i))))).mpr rfl
      let rowY (i : Fin (randCopies n)) : Transcript (1 + P.proofSize.eval (cap.eval n)) :=
        Fin.addCases (fun _ => characteristic O (F.generate (beforeInput (List.ofFn x) (ts i)))) (pi i)
      obtain ⟨y, hy⟩ := Decode.rows_onto (randCopies n) (Decode.bits_onto _) rowY
      refine ⟨y, ?_⟩
      simp only [test, hpr, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, id_eq,
        forall_exists_index, forall_apply_eq_imp_iff, beq_iff_eq]
      have hry (i : Fin (randCopies n)) : readTable y i = rowY i := congrFun hy i
      have h1 (i : Fin (randCopies n)) :
          (readPair (m := 1) (n := P.proofSize.eval (cap.eval n)) (rowY i)).1 0 =
            characteristic O (F.generate (beforeInput (List.ofFn x) (ts i))) := rfl
      have h2 (i : Fin (randCopies n)) :
          (readPair (m := 1) (n := P.proofSize.eval (cap.eval n)) (rowY i)).2 = pi i := by
        funext s; simp [rowY, readPair]
      refine ⟨fun i => by rw [hrt i, hry i, h1 i, h2 i]; exact hpi i, ?_⟩
      simp only [hry, h1]; exact hmaj

theorem fixed_mod_ph_two_sided_advice (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) {L : List Bool → Prop} (hL : InPH L) :
    TwoSidedAdvice L := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : q₀ ≠ 1)
  exact two_sided_advice_of_random_reduction (toda_ogiwara_prime_uniform p hp hL)
    (fixed_mod_two_sided_advice p hp (inBPPNPBatch_of_dvd (by omega) hp.pos hd h))

theorem fixed_mod_composite_two_sided_advice (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) : TwoSidedAdvice (modLanguage q₀) := by
  have hph : InPH (modLanguage q₀) := (congrFun (fixed_mod_in_ph_batch q₀ hq h).1 (modLanguage q₀)).mpr h
  exact fixed_mod_ph_two_sided_advice q₀ hq h hph

end NPOracle.FixedModH2
