import Paper.NegativeRawModel
import Paper.NegativeSharp
import Theoretical.Hierarchy.Advice.RawParityWitness

namespace NPOracle.NegativeRaw

open LocalArithmetization LocalArithmetization.CoordinateCircuit BinaryResidue BitEmit TodaExistential.Timed AdaptiveSATBlocks

theorem uniform : NegativeSharp.Uniform D := by
  constructor
  · exact (Writes.input id).length.add (Counts.constant _ 2)
  intro X s w x hw hx
  let n := fun z => (w z).length
  let p := fun z => readPair (m := n z) (n := 2) (x z)
  have base : Writes s (fun z => List.ofFn (p z).1) := by
    apply Writes.digits hw.length
    exact Tests.digit (f := fun r : Rows n => x r.1) (hx.row n)
      (fun r => r.2.castAdd 2) (Counts.column s n)
  have flag (j : Fin 2) : Tests s (fun z => (p z).2 j) :=
    Tests.digit (f := x) hx (fun z => j.natAdd (n z))
      (hw.length.add (Counts.constant s j.val))
  exact ((RawPorts.check (x := fun z => (p z).1) hw base).and (flag 0).not).and (flag 1)

theorem valid {w : List Bool} {q : CircuitQuery} (h : readParityCircuit w = some q)
    (x : Transcript (w.length + 2)) :
    D.eval w x = NegativePulse.output (circuitWitnessAtWidth (read_arity_nodes_le h).1 q.2) x := by
  simp only [D,NegativePulse.output,rawParityWitness,h,dite_eq_left (read_arity_nodes_le h).1]

theorem invalid {w : List Bool} (h : readParityCircuit w = none) (x : Transcript (w.length + 2)) :
    D.eval w x = false := by
  simp [D,NegativePulse.output,rawParityWitness,h]

theorem sharp : InSharpP (NegativeSharp.flips D) := NegativeSharp.sharp D uniform

end NPOracle.NegativeRaw
