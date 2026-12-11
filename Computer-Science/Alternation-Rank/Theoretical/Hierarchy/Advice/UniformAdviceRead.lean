import Theoretical.Hierarchy.Advice.UniformAdviceModel
import Theoretical.Hierarchy.Advice.UniformAdviceSize
import Theoretical.Machines.BitOracle.BitBlockRows

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BinaryIrreducible BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

variable {X : Type} {s : X → List Bool} {n : X → Nat}

private theorem unary_lead {k : Nat} (b : Transcript k) :
    (indexOnes.apply false (List.ofFn b)).length = (Decode.unary k b).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ,Decode.unary]
    cases e : b 0 with
    | false =>
      have h := first_ones 0 (List.ofFn (Fin.tail b))
      exact congrArg List.length h
    | true => exact congrArg Nat.succ (ih (Fin.tail b))

variable (A : PolynomialSATBatchDecision)

noncomputable def sampleWidth (n : Nat) := UniformLine.coins n + copies n * seeds A n

theorem sample_width (hn : Counts s n) : Counts s (fun a => sampleWidth A (n a)) :=
  (UniformLine.parameters hn).2.2.1.add ((repeats_writer hn).mul ((limit_writer hn).eval A.coins))

theorem threshold_writer (hn : Counts s n) (row : ∀ a, Transcript (rowBits A (n a)))
    (hr : Writes s (fun a => List.ofFn (row a))) :
    Counts s (fun a => (Decode.row A (n a) (row a)).2.val) := by
  let m := fun a => trials A (n a) * sampleWidth A (n a)
  let k := fun a => trials A (n a) * positions A (n a)
  have hm := (copies_writer A hn).mul (sample_width A hn)
  have split := Writes.blocks (n := k) (bits := row) hm hr
  exact split.2.ones.same fun a => unary_lead (readPair (m := m a) (n := k a) (row a)).2

theorem sample_writer (hn : Counts s n) (row : ∀ a, Transcript (rowBits A (n a)))
    (hr : Writes s (fun a => List.ofFn (row a))) (i : ∀ a, Fin (trials A (n a)))
    (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => List.ofFn (readTable (m := trials A (n a)) (n := sampleWidth A (n a))
      (readPair (n := trials A (n a) * positions A (n a)) (row a)).1 (i a))) := by
  have hw := sample_width A hn
  have split := Writes.blocks (n := fun a => trials A (n a) * positions A (n a))
    (bits := row) ((copies_writer A hn).mul hw) hr
  exact Writes.subrow (m := fun a => trials A (n a)) hw split.1 i hi

theorem random_writer (hn : Counts s n) (row : ∀ a, Transcript (rowBits A (n a)))
    (hr : Writes s (fun a => List.ofFn (row a))) (i : ∀ a, Fin (trials A (n a)))
    (hi : Counts s (fun a => (i a).val)) (j : ∀ a, Fin (copies (n a)))
    (hj : Counts s (fun a => (j a).val)) :
    Writes s (fun a => List.ofFn (((Decode.row A (n a) (row a)).1 (i a)).2 (j a))) := by
  have data := sample_writer A hn row hr i hi
  have coins := (UniformLine.parameters hn).2.2.1
  have split := Writes.blocks (n := fun a => copies (n a) * seeds A (n a)) coins data
  exact Writes.subrow (m := fun a => copies (n a)) ((limit_writer hn).eval A.coins) split.2 j hj

end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform
