import Theoretical.Hierarchy.Advice.UniformAdviceVote
import Theoretical.Hierarchy.Advice.UniformAdviceEvidence
import Theoretical.Hierarchy.Advice.UniformSATCertificates
import Theoretical.Hierarchy.Advice.TimedAdviceModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BinaryIrreducible BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

variable {X : Type} {s : X → List Bool} {n : X → Nat}

attribute [local irreducible] positions rowBits evidenceBits slots width limit
  degreeBound selectedParityFieldWidth adviceTapeCount parityRepeats

variable (A : PolynomialSATBatchDecision)

theorem verify_writer (hn : Counts s n) (x : ∀ a, Transcript (n a))
    (hx : Writes s (fun a => List.ofFn (x a)))
    (row : ∀ a, Transcript (rowBits A (n a))) (hr : Writes s (fun a => List.ofFn (row a)))
    {g : X → Bool} (hg : Tests s g)
    (ev : ∀ a, Transcript (evidenceBits A (n a))) (he : Writes s (fun a => List.ofFn (ev a))) :
    Tests s (fun a => verifyBits A (n a) (x a) (row a) (g a) (ev a)) := by
  let t := fun a => trials A (n a)
  let p := fun a => positions A (n a)
  let k := fun a => t a * p a
  let d := fun a => Decode.row A (n a) (row a)
  let e := fun a => Decode.evidence A (n a) (ev a)
  let qr := fun a i j => occurrence A (n a) (x a) ((d a).1 i) j
  let ij := fun z : Rows k => (finProdFinEquiv.symm z.2 : Fin (t z.1) × Fin (p z.1))
  let i := fun z => (ij z).1
  let j := fun z => (ij z).2
  have count := copies_writer A hn
  have hp := positions_writer A hn
  have hi : Counts (rowInput s k) (fun z => (i z).val) := (Counts.column s k).div (hp.row k)
  have hj : Counts (rowInput s k) (fun z => (j z).val) := (Counts.column s k).mod (hp.row k)
  refine certificates_writer count hp (threshold_writer A hn row hr) hg
    (fun a u v => paddedCircuit (width A (limit (n a))) (qr a u v))
    (fun a u => prediction A (n a) (x a) ((d a).1 u)) (fun a => (e a).1) (fun a => (e a).2) ?_ ?_ ?_
  · have mask := mask_writer A (hn.row k) (fun z => ev z.1) (he.row k) i hi
    exact Tests.digit (f := fun z : Rows k => (e z.1).1 (i z)) mask j hj
  · have q := occurrence_writer A (hn.row k) (fun z => x z.1) (hx.row k)
      (fun z => row z.1) (hr.row k) i hi j hj
    have v := assignment_writer A (hn.row k) (fun z => ev z.1) (he.row k) i hi j hj
    exact SATPorts.padded_writer q (fun z => (e z.1).2 (i z) (j z)) v (fun z => size A _ _ _ _)
  · have mask := mask_writer A (hn.row t) (fun z => ev z.1) (he.row t)
      (fun z => z.2) (Counts.column s t)
    exact prediction_writer A (hn.row t) (fun z => x z.1) (hx.row t)
      (fun z => row z.1) (hr.row t) (fun z => z.2) (Counts.column s t) _ mask

theorem parse {a p : Nat → Nat} :
    let s := input (a := a) (p := p)
    Writes s (fun z => List.ofFn z.2.1) ∧ Writes s (fun z => List.ofFn z.2.2.1) ∧
    Tests s (fun z => z.2.2.2.1) ∧ Writes s (fun z => List.ofFn z.2.2.2.2) := by
  intro s
  obtain ⟨x,h⟩ := read_frame (s := s) (w := fun z => List.ofFn z.2.1)
    (r := fun z => SATQueryCertificate.frame (List.ofFn z.2.2.1) (z.2.2.2.1 :: List.ofFn z.2.2.2.2))
    (Writes.input s)
  obtain ⟨row,tail⟩ := read_frame (s := s) (w := fun z => List.ofFn z.2.2.1)
    (r := fun z => z.2.2.2.1 :: List.ofFn z.2.2.2.2) h
  exact ⟨x,row,tail.head,tail.drop (Counts.constant s 1)⟩

theorem timed : RowClock A := by
  obtain ⟨r,e⟩ := advice_size_writer A (Writes.input (id : List Bool → List Bool)).length
  obtain ⟨hx,hr,hg,he⟩ := parse (a := rowBits A) (p := evidenceBits A)
  exact ⟨r,e,verify_writer A (hx.length.same (fun _ => List.length_ofFn))
    (fun z => z.2.1) hx (fun z => z.2.2.1) hr hg (fun z => z.2.2.2.2) he⟩

end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform
