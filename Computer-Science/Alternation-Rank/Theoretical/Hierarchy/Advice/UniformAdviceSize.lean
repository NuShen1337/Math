import Theoretical.Hierarchy.Advice.UniformParityLine
import Theoretical.Hierarchy.Advice.UniformParitySetup
import Theoretical.Hierarchy.Toda.TodaAdviceCheckModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BitOracleReplace

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

variable {X : Type} {s : X → List Bool} {n : X → Nat}

theorem limit_writer (hn : Counts s n) : Counts s (fun a => limit (n a)) := by
  let c := Counts.constant s
  obtain ⟨h,q,_⟩ := UniformLine.parameters hn
  have r := UniformCheck.rounds hn
  have g := (parity_constraints_writer hn).length
  have v := r.add ((g.add (c 1)).mul h)
  have q4 : Counts s (fun a => (2 ^ selectedParityFieldWidth (n a)) ^ 4) := by
    exact ((q.mul q).mul (q.mul q)).same (fun _ => by ring)
  have extra := (c 1).add (q4.mul ((c 11).add ((c 4).mul h)))
  have size := (((c 5).add ((c 2).mul h)).add (g.mul extra)).add
    (q.mul ((c 1).add ((c 2).mul h)))
  exact (v.add (c 1)).add ((v.add (c 3)).add (((c 5).add v).mul size))

theorem repeats_writer (hn : Counts s n) :
    Counts s (fun a => parityRepeats (n a) (selectedParityFieldWidth (n a))) := by
  let c := Counts.constant s
  have d := (parity_constraints_writer hn).degree
  have h := (UniformLine.parameters hn).1
  exact (c 2).mul ((c 8).mul (((c 100).mul (d.add (c 1))).mul h))

variable (A : PolynomialSATBatchDecision)

theorem slots_writer (hn : Counts s n) : Counts s (fun a => slots A (n a)) :=
  (hn.eval A.time).add (Counts.constant s 1)

theorem width_writer (hn : Counts s n) : Counts s (fun a => width A (n a)) :=
  ((((Counts.constant s 2).mul hn).add (Counts.constant s 1)).add (hn.eval A.coins)).add
    ((hn.eval A.time).mul (Counts.constant s (pushBound A.machine)))

theorem positions_writer (hn : Counts s n) :
    Counts s (fun a => positions A (n a)) := by
  have d := (parity_constraints_writer hn).degree
  have h := (UniformLine.parameters hn).1
  exact (d.add (Counts.constant s 1)).mul (h.mul
    ((repeats_writer hn).mul (slots_writer A (limit_writer hn))))

theorem copies_writer (hn : Counts s n) :
    Counts s (fun a => adviceTapeCount (n a) (positions A (n a))) := by
  have p := positions_writer A hn
  have k := (Counts.constant s 4800).mul (hn.add (Counts.constant s 1))
  exact (k.mul (p.mul p)).same fun a => by rw [adviceTapeCount,pow_two]

theorem advice_size_writer (hn : Counts s n) :
    Counts s (fun a => rowBits A (n a)) ∧ Counts s (fun a => evidenceBits A (n a)) := by
  have k := copies_writer A hn
  have p := positions_writer A hn
  have u := limit_writer hn
  have r := repeats_writer hn
  have h := (UniformLine.parameters hn).1
  exact ⟨(k.mul ((hn.mul h).add (r.mul (u.eval A.coins)))).add (k.mul p),
    (k.mul p).mul ((Counts.constant s 1).add (width_writer A u))⟩

end NPOracle.TodaExistential.Timed.PaddedBatch
