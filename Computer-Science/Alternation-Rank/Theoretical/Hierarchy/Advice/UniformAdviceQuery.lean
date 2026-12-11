import Theoretical.Hierarchy.Advice.UniformAdviceRead
import Theoretical.Hierarchy.Advice.UniformPaddedBatch
import Theoretical.Hierarchy.Advice.RawParityTimedAffine

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BinaryIrreducible BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

variable {X : Type} {s : X → List Bool} {n : X → Nat}

variable (A : PolynomialSATBatchDecision)

theorem coordinate_writer (hn : Counts s n) (x : ∀ a, Transcript (n a))
    (hx : Writes s (fun a => List.ofFn (x a)))
    (row : ∀ a, Transcript (rowBits A (n a))) (hr : Writes s (fun a => List.ofFn (row a)))
    (i : ∀ a, Fin (trials A (n a))) (hi : Counts s (fun a => (i a).val))
    (j : ∀ a, Fin (degree (n a)+1)) (hj : Counts s (fun a => (j a).val))
    (k : ∀ a, Fin (arity (n a))) (hk : Counts s (fun a => (k a).val)) :
    Writes s (fun a => coordinate (n a) (x a) (((Decode.row A (n a) (row a)).1 (i a)).1) (j a) (k a)) := by
  have data := sample_writer A hn row hr i hi
  obtain ⟨bits,_,coins,_⟩ := UniformLine.parameters hn
  have split := Writes.blocks (n := fun a => copies (n a) * seeds A (n a)) coins data
  have queries := UniformLine.questions hn x hx _ split.1
  let slot := fun a => finProdFinEquiv (j a,k a)
  have addr : Counts s (fun a => (slot a).val) := hk.add (bits.mul hj)
  refine (queries.pull (fun a => ⟨a,slot a⟩) (addr.unary.append (Writes.input s))).eq fun a => ?_
  rw [UniformLine.query,parityAffineQueries,show slot a = finProdFinEquiv (j a,k a) from rfl,
    Equiv.symm_apply_apply]
  rfl

theorem occurrence_writer (hn : Counts s n) (x : ∀ a, Transcript (n a))
    (hx : Writes s (fun a => List.ofFn (x a)))
    (row : ∀ a, Transcript (rowBits A (n a))) (hr : Writes s (fun a => List.ofFn (row a)))
    (i : ∀ a, Fin (trials A (n a))) (hi : Counts s (fun a => (i a).val))
    (k : ∀ a, Fin (positions A (n a))) (hk : Counts s (fun a => (k a).val)) :
    Writes s (fun a => occurrence A (n a) (x a) ((Decode.row A (n a) (row a)).1 (i a)) (k a)) := by
  let ji := fun a => (finProdFinEquiv.symm (k a) :
    Fin (degree (n a)+1) × Fin (arity (n a) * block A (n a)))
  let ir := fun a => (finProdFinEquiv.symm (ji a).2 : Fin (arity (n a)) × Fin (block A (n a)))
  let rs := fun a => (finProdFinEquiv.symm (ir a).2 : Fin (copies (n a)) × Fin (slots A (limit (n a))))
  have hl := limit_writer hn
  have ns := slots_writer A hl
  have br := (repeats_writer hn).mul ns
  have b := (UniformLine.parameters hn).1.mul br
  have w := coordinate_writer A hn x hx row hr i hi (fun a => (ji a).1)
    (hk.div b) (fun a => (ir a).1) ((hk.mod b).div br)
  have t := random_writer A hn row hr i hi (fun a => (rs a).1) (((hk.mod b).mod br).div ns)
  exact query_writer A hl w _ t (fun a => (rs a).2) (((hk.mod b).mod br).mod ns)

theorem size (n : Nat) (x : Transcript n) (u : Sample A n) (k : Fin (positions A n)) :
    (occurrence A n x u k).length ≤ width A (limit n) := by
  obtain ⟨m,hm,irr,_⟩ := selected_parity_field n
  have h := Option.some.inj (hm.symm.trans (UniformLine.found n))
  subst m
  let : Fact (Irreducible (monicCandidate _ (UniformLine.modulus n))) := ⟨irr⟩
  let : DecidableEq (Residue (UniformLine.modulus n)) := Classical.decEq _
  obtain ⟨e,c,he,hc⟩ := quotient_coordinates_exist (UniformLine.modulus n)
  apply query_bound
  have hh : 0 < selectedParityFieldWidth n := width_pos _ _
  exact parity_coordinate_word_bound n _ hh e he c hc _ _

end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform
