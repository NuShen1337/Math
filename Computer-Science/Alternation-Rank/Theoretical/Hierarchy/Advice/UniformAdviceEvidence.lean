import Theoretical.Hierarchy.Advice.UniformAdviceRead

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BinaryIrreducible BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

variable {X : Type} {s : X → List Bool} {n : X → Nat}

private theorem front {m : X → Nat} (hm : Counts s m)
    (b : ∀ a, Transcript (n a)) (hb : Writes s (fun a => List.ofFn (b a)))
    (le : ∀ a, m a ≤ n a) :
    Writes s (fun a => List.ofFn (padCoinPrefix (le a) (b a))) := by
  apply Writes.digits hm
  exact Tests.digit (f := fun z : Rows m => b z.1) (hb.row m)
    (fun z => z.2.castLE (le z.1)) (Counts.column s m)

variable (A : PolynomialSATBatchDecision)

noncomputable section

private abbrev masks (n : Nat) := trials A n * positions A n
private abbrev proofs (n : Nat) := trials A n * (positions A n * width A (limit n))

private theorem fits (n : Nat) : masks A n + proofs A n ≤ evidenceBits A n := by
  unfold masks proofs trials evidenceBits
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,le_refl]

private theorem split (hn : Counts s n) (ev : ∀ a, Transcript (evidenceBits A (n a)))
    (he : Writes s (fun a => List.ofFn (ev a))) :
    Writes s (fun a => List.ofFn (readPair (m := masks A (n a)) (n := proofs A (n a))
      (padCoinPrefix (fits A (n a)) (ev a))).1) ∧
    Writes s (fun a => List.ofFn (readPair (m := masks A (n a)) (n := proofs A (n a))
      (padCoinPrefix (fits A (n a)) (ev a))).2) := by
  have t := copies_writer A hn
  have p := positions_writer A hn
  have w := width_writer A (limit_writer hn)
  have b := front ((t.mul p).add (t.mul (p.mul w))) ev he (fun a => fits A (n a))
  exact Writes.blocks (n := fun a => proofs A (n a)) (t.mul p) b

theorem mask_writer (hn : Counts s n) (ev : ∀ a, Transcript (evidenceBits A (n a)))
    (he : Writes s (fun a => List.ofFn (ev a))) (i : ∀ a, Fin (trials A (n a)))
    (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => List.ofFn ((Decode.evidence A (n a) (ev a)).1 (i a))) :=
  Writes.subrow (m := fun a => trials A (n a)) (positions_writer A hn) (split A hn ev he).1 i hi

theorem assignment_writer (hn : Counts s n) (ev : ∀ a, Transcript (evidenceBits A (n a)))
    (he : Writes s (fun a => List.ofFn (ev a))) (i : ∀ a, Fin (trials A (n a)))
    (hi : Counts s (fun a => (i a).val)) (k : ∀ a, Fin (positions A (n a)))
    (hk : Counts s (fun a => (k a).val)) :
    Writes s (fun a => List.ofFn ((Decode.evidence A (n a) (ev a)).2 (i a) (k a))) := by
  have w := width_writer A (limit_writer hn)
  have block := Writes.subrow (m := fun a => trials A (n a)) ((positions_writer A hn).mul w)
    (split A hn ev he).2 i hi
  exact Writes.subrow (m := fun a => positions A (n a)) w block k hk

end

end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform
