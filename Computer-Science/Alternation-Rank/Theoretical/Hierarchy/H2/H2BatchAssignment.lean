import Theoretical.Hierarchy.H2.H2WholeRowCoverage

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Parallel

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks H2Closure
open FirstAssignment (cap code bounds code_timed)

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable (B : PolynomialSATBatchDecision) {L : List Bool → Prop} {m : Nat}

abbrev Coins (m : Nat) := Transcript (B.coins.eval m)
abbrev Seeds (m : Nat) := Fin (trials B (m + 1)) → Coins B m

def run (w : BoundedWord m) (u : Coins B m) : Bool :=
  (simulator B m).output w.val u (fun j => answerBit (query B m w.val u j))

def read (w : BoundedWord m) (a : Seeds B m) : Bool :=
  decide (trials B (m + 1) < 2 * countBits (fun i => run B w (a i)))

def err (L : List Bool → Prop) (w : BoundedWord m) (a : Seeds B m) :=
  read B w a ≠ characteristic L w.val

def correct (L : List Bool → Prop) :=
  ∀ w : List Bool, 3 * eventCount (Transcript (B.coins.eval w.length)) (fun u =>
    B.output answerBit w u ≠ characteristic L w) ≤ Fintype.card (Transcript (B.coins.eval w.length))

theorem one (ok : correct B L) (w : BoundedWord m) :
    3 * 2 ^ (m + 1) * eventCount _ (err B L w) ≤ Fintype.card (Seeds B m) := by
  let bad := fun u => run B w u ≠ characteristic L w.val
  have h : 3 * eventCount _ bad ≤ Fintype.card (Coins B m) :=
    error B m 3 ok w.val w.property
  refine le_trans (Nat.mul_le_mul_left _ (eventCount_mono ?_)) (tail B bad h (m + 1))
  intro a wrong
  exact Classical.byContradiction fun h =>
    wrong (count_win (fun i => run B w (a i)) (characteristic L w.val) h).1

/-- The same seed table answers every word up to the given cap. It
does not depend on the query, the tie-breaking order, or the bit. -/
theorem all (ok : correct B L) (m : Nat) :
    3 * eventCount _ (fun a => ∃ w : BoundedWord m, err B L w a) ≤
      Fintype.card (Seeds B m) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ (m + 1) by positivity)
  rw [← mul_assoc, mul_comm _ 3]
  refine (Nat.mul_le_mul_left _ (eventCount_union_fin (err B L))).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun w _ => one B ok w)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans_eq (bounded_word_card m))

variable {w : Nat}

def instanceWord (q : BoundedWord w) (r : Transcript w) (j : Fin w) : BoundedWord (cap w) :=
  ⟨code q r j, (bounds q r j).2⟩

def generate (q : BoundedWord w) (r : Transcript w) (a : Seeds B (cap w)) : Transcript w :=
  fun j => read B (instanceWord q r j) a

def validAll (w : Nat) (a : Seeds B (cap w)) :=
  ∀ (q : BoundedWord w) (r : Transcript w), (∃ y, (paddedCircuit w q.val).eval y = true) →
    (paddedCircuit w q.val).eval (generate B q r a) = true ∧
    ((paddedCircuit w q.val).eval r = true → generate B q r a = r)

theorem success (ok : correct B L)
    (spec : ∀ d (q : BoundedWord d) (r : Transcript d) (j : Fin d),
      L (code q r j) ↔ FirstAssignment.bit q.val r j) (w : Nat) :
    3 * eventCount _ (fun a => ¬ validAll B w a) ≤ Fintype.card (Seeds B (cap w)) := by
  refine le_trans (Nat.mul_le_mul_left _ (eventCount_mono ?_)) (all B ok (cap w))
  intro a failure
  by_contra! good
  apply failure
  intro q r sat
  have answer (i) : generate B q r a i = true ↔ FirstAssignment.bit q.val r i := by
    have h : read B (instanceWord q r i) a = characteristic L (code q r i) :=
      not_ne_iff.mp (good (instanceWord q r i))
    rw [generate, h]
    exact (@decide_eq_true_iff (L (code q r i)) (Classical.propDecidable _)).trans (spec w q r i)
  obtain ⟨x, hx, bits⟩ := FirstAssignment.coherent q.val r sat
  have eq : generate B q r a = x :=
    funext fun i => Bool.eq_iff_iff.mpr ((answer i).trans (bits i))
  refine ⟨eq.symm ▸ hx, fun hr => funext fun i => ?_⟩
  exact Bool.eq_iff_iff.mpr ((answer i).trans (FirstAssignment.prefer _ _ hr _))

/-- The parity assumption supplies one nonadaptive SAT batch for
coherent search. Evaluation still uses the SAT answers. -/
theorem from_parity (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ B : PolynomialSATBatchDecision, ∀ w,
      3 * eventCount _ (fun a => ¬ validAll B w a) ≤ Fintype.card (Seeds B (cap w)) := by
  obtain ⟨L, hL, spec⟩ := FirstAssignment.language
  obtain ⟨A, ok⟩ := batch_np_iff_sat.mp (batch_ph h (sigma_two_ph hL))
  exact ⟨A, success A ok spec⟩

/-- The batch has one block per target bit, then one subblock per
repetition. Its query words are independent of every returned bit. -/
def reps (w : Nat) := trials B (cap w + 1)
def seedBits (w : Nat) := reps B w * B.coins.eval (cap w)
def answers (w : Nat) := w * (reps B w * slots B (cap w))

def decode (a : Transcript (seedBits B w)) : Seeds B (cap w) := readTable a

def ask (q : BoundedWord w) (r : Transcript w) (a : Transcript (seedBits B w))
    (i : Fin (answers B w)) : List Bool :=
  let jp : Fin w × Fin (reps B w * slots B (cap w)) := finProdFinEquiv.symm i
  let sk : Fin (reps B w) × Fin (slots B (cap w)) := finProdFinEquiv.symm jp.2
  query B (cap w) (code q r jp.1) (decode B a sk.1) sk.2

def post (q : BoundedWord w) (r : Transcript w) (a : Transcript (seedBits B w))
    (y : Transcript (answers B w)) : Transcript w :=
  fun j => decide (reps B w < 2 * countBits (fun s =>
    (simulator B (cap w)).output (code q r j) (decode B a s) (readTable (readTable y j) s)))

theorem post_ask (q : BoundedWord w) (r : Transcript w) (a : Transcript (seedBits B w)) :
    post B q r a (fun i => answerBit (ask B q r a i)) = generate B q r (decode B a) := by
  funext j
  have block (u : Fin (reps B w)) :
      readTable (m := reps B w) (n := slots B (cap w))
        (readTable (fun i => answerBit (ask B q r a i)) j) u =
        fun k => answerBit (query B (cap w) (code q r j) (decode B a u) k) := by
    funext k
    simp only [readTable, ask, Equiv.symm_apply_apply]
  have out : (fun u : Fin (reps B w) => (simulator B (cap w)).output (code q r j)
      (decode B a u) (readTable (readTable (fun i => answerBit (ask B q r a i)) j) u)) =
      fun u => run B (instanceWord q r j) (decode B a u) := by
    funext u
    exact congrArg ((simulator B (cap w)).output (code q r j) (decode B a u)) (block u)
  exact congrArg (fun v => decide (reps B w < 2 * countBits v)) out

section Clock

variable {Z : Type} {s : Z → List Bool} {W : Z → Nat}

private theorem cap_clock (hw : Counts s W) : Counts s (fun z => cap (W z)) :=
  ((Counts.constant _ 5).mul hw).add (Counts.constant _ 2)

theorem clocks (hw : Counts s W) :
    Counts s (fun z => seedBits B (W z)) ∧ Counts s (fun z => answers B (W z)) := by
  have hc := cap_clock hw
  have ht := copies_writer B (hc.add (Counts.constant _ 1))
  exact ⟨ht.mul (hc.eval B.coins), hw.mul (ht.mul (slots_writer B hc))⟩

theorem ask_writer (hw : Counts s W)
    (q : ∀ z, BoundedWord (W z)) (hq : Writes s (fun z => (q z).val))
    (r : ∀ z, Transcript (W z)) (hr : Writes s (fun z => List.ofFn (r z)))
    (a : ∀ z, Transcript (seedBits B (W z))) (ha : Writes s (fun z => List.ofFn (a z)))
    (i : ∀ z, Fin (answers B (W z))) (hi : Counts s (fun z => (i z).val)) :
    Writes s (fun z => ask B (q z) (r z) (a z) (i z)) := by
  let jp := fun z => (finProdFinEquiv.symm (i z) :
    Fin (W z) × Fin (reps B (W z) * slots B (cap (W z))))
  let sk := fun z => (finProdFinEquiv.symm (jp z).2 :
    Fin (reps B (W z)) × Fin (slots B (cap (W z))))
  have hc := cap_clock hw
  have ht := copies_writer B (hc.add (Counts.constant _ 1))
  have hs := slots_writer B hc
  have pos := hi.mod (ht.mul hs)
  have req := code_timed q r (fun z => (jp z).1) hq hr (hi.div (ht.mul hs))
  have u := Writes.subrow (hc.eval B.coins) (bits := a) ha (fun z => (sk z).1) (pos.div hs)
  exact query_writer B hc req _ u (fun z => (sk z).2) (pos.mod hs)

theorem post_writer (hw : Counts s W)
    (q : ∀ z, BoundedWord (W z)) (hq : Writes s (fun z => (q z).val))
    (r : ∀ z, Transcript (W z)) (hr : Writes s (fun z => List.ofFn (r z)))
    (a : ∀ z, Transcript (seedBits B (W z))) (ha : Writes s (fun z => List.ofFn (a z)))
    (y : ∀ z, Transcript (answers B (W z))) (hy : Writes s (fun z => List.ofFn (y z))) :
    Writes s (fun z => List.ofFn (post B (q z) (r z) (a z) (y z))) := by
  apply Writes.digits hw
  let t := fun z : Rows W => reps B (W z.1)
  let out := fun (z : Rows W) (i : Fin (t z)) =>
    (simulator B (cap (W z.1))).output (code (q z.1) (r z.1) z.2) (decode B (a z.1) i)
      (readTable (readTable (y z.1) z.2) i)
  have hc := cap_clock hw
  have ht := copies_writer B (hc.add (Counts.constant _ 1))
  have hs := slots_writer B hc
  have col := Counts.column s W
  have req := code_timed (fun z : Rows W => q z.1) (fun z => r z.1) (fun z => z.2)
    (hq.row W) (hr.row W) col
  have answers' := Writes.subrow ((ht.mul hs).row W) (bits := fun z => y z.1)
    (hy.row W) (fun z => z.2) col
  have step := Counts.column (rowInput s W) t
  have seed := Writes.subrow (((hc.eval B.coins).row W).row t)
    (bits := fun z => a z.1.1) ((ha.row W).row t) (fun z => z.2) step
  have block := Writes.subrow ((hs.row W).row t)
    (bits := fun z => readTable (y z.1.1) z.1.2) (answers'.row t) (fun z => z.2) step
  have timed : Tests (rowInput (rowInput s W) t) (fun z => out z.1 z.2) :=
    simulator_writer B ((hc.row W).row t) (req.row t) _ seed _ block
  exact (ht.row W).lt ((Counts.constant _ 2).mul (Counts.bits (ht.row W) out timed))

end Clock

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Parallel
