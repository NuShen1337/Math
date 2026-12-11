import Theoretical.Hierarchy.Advice.UniformAdviceQuery

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BinaryIrreducible BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

variable {X : Type} {s : X → List Bool} {n : X → Nat}

open BinaryResidue.Uniform

attribute [local irreducible] degreeBound limit slots width
  parityErrorDenominator amplificationCopies adviceTapeCount rowBits

variable (A : PolynomialSATBatchDecision)

theorem votes_writer (hn : Counts s n) {w : X → List Bool} (hw : Writes s w)
    (row : ∀ a, Transcript (rowBits A (n a))) (hr : Writes s (fun a => List.ofFn (row a)))
    (i : ∀ a, Fin (trials A (n a))) (hi : Counts s (fun a => (i a).val))
    (bits : ∀ a, Transcript (block A (n a))) (hb : Writes s (fun a => List.ofFn (bits a))) :
    Tests s (fun a => votes A (n a) (w a) (((Decode.row A (n a) (row a)).1 (i a)).2) (bits a)) := by
  let r := fun a => copies (n a)
  have h := limit_writer hn
  have nr := repeats_writer hn
  have half : Counts s (fun a => amplificationCopies (parityErrorDenominator (n a) (arity (n a)))) :=
    (nr.div (Counts.constant s 2)).same fun a => by rw [parityRepeats,Nat.mul_div_cancel_left _ (by decide)]
  have t := random_writer A (hn.row r) (fun z => row z.1) (hr.row r) (fun z => i z.1)
    (hi.row r) (fun z => z.2) (Counts.column s r)
  have b := Writes.subrow (m := fun z : Rows r => r z.1) ((slots_writer A h).row r)
    (bits := fun z => bits z.1) (hb.row r) (fun z => z.2) (Counts.column s r)
  have v := simulator_writer A (h.row r) (hw.row r) _ t _ b
  exact half.lt (Counts.bits nr (fun a j =>
    (simulator A (limit (n a))).output (w a)
      (((Decode.row A (n a) (row a)).1 (i a)).2 j) (readTable (bits a) j)) v)

private theorem unpack {h : X → Nat} (hh : Counts s h) (v : ∀ a, Transcript (h a))
    (t : Tests (rowInput s h) (fun z => v z.1 z.2)) :
    Writes s (fun a => coeffs (unpackParityPoint (v a))) := by
  apply Writes.digits hh
  exact t.same fun _ => (coefficientCode.apply_symm_apply _).symm

theorem sample_value (hn : Counts s n) (x : ∀ a, Transcript (n a))
    (hx : Writes s (fun a => List.ofFn (x a)))
    (row : ∀ a, Transcript (rowBits A (n a))) (hr : Writes s (fun a => List.ofFn (row a)))
    (i : ∀ a, Fin (trials A (n a))) (hi : Counts s (fun a => (i a).val))
    (mask : ∀ a, Transcript (positions A (n a))) (hm : Writes s (fun a => List.ofFn (mask a)))
    (j : ∀ a, Fin (degree (n a)+1)) (hj : Counts s (fun a => (j a).val)) :
    Writes s (fun a => coeffs (samples A (n a) (x a) ((Decode.row A (n a) (row a)).1 (i a))
      (mask a) (j a))) := by
  let h := fun a => arity (n a)
  have hh := (UniformLine.parameters hn).1
  have br := (repeats_writer hn).mul (slots_writer A (limit_writer hn))
  have blockJ := Writes.subrow (m := fun a => degree (n a)+1)
    (hh.mul br) (bits := mask) hm j hj
  have bs := Writes.subrow (m := fun z : Rows h => h z.1) (br.row h) (blockJ.row h)
    (fun z => z.2) (Counts.column s h)
  have q := coordinate_writer A (hn.row h) (fun z => x z.1) (hx.row h) (fun z => row z.1)
    (hr.row h) (fun z => i z.1) (hi.row h) (fun z => j z.1) (hj.row h) (fun z => z.2)
    (Counts.column s h)
  have v := votes_writer A (hn.row h) q (fun z => row z.1) (hr.row h) (fun z => i z.1) (hi.row h) _ bs
  unfold samples
  apply unpack hh
  exact v

theorem prediction_writer (hn : Counts s n) (x : ∀ a, Transcript (n a))
    (hx : Writes s (fun a => List.ofFn (x a)))
    (row : ∀ a, Transcript (rowBits A (n a))) (hr : Writes s (fun a => List.ofFn (row a)))
    (i : ∀ a, Fin (trials A (n a))) (hi : Counts s (fun a => (i a).val))
    (mask : ∀ a, Transcript (positions A (n a))) (hm : Writes s (fun a => List.ofFn (mask a))) :
    Tests s (fun a => prediction A (n a) (x a) ((Decode.row A (n a) (row a)).1 (i a)) (mask a)) := by
  let m := fun a => degree (n a)+1
  obtain ⟨hh,card,_,_,hp⟩ := UniformLine.parameters hn
  have hd := (parity_constraints_writer hn).degree
  have v := sample_value A (hn.row m) (fun z => x z.1) (hx.row m)
    (fun z => row z.1) (hr.row m) (fun z => i z.1) (hi.row m)
    (fun z => mask z.1) (hm.row m) (fun z => z.2) (Counts.column s m)
  have pos (a) : 0 < arity (n a) := by rw [arity,selectedParityFieldWidth]; exact width_pos _ _
  have result := interpolation_writer hh card pos hp hd
    (fun a => selectedParityNodes (n a))
    (fun a => samples A (n a) (x a) ((Decode.row A (n a) (row a)).1 (i a)) (mask a))
    (selected_nodes hn hd) v (zero_writer hh)
  exact equal_writer hh result (one_writer hh)

end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform
