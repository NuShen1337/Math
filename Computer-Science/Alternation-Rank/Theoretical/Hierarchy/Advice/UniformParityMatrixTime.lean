import Theoretical.Hierarchy.Advice.UniformParityChallengeTime
import Theoretical.Hierarchy.Advice.UniformParityPathTime

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

attribute [local irreducible] coins slots degreeBound

variable {X : Type} {s w : X → List Bool} {m : X → Nat} {b : X → Bool}
variable (P : AdviceTable)

theorem all_writer (hm : Counts s m) (a : ∀ x, P.RowsAt (m x))
    (ha : Writes s (fun x => List.ofFn (a x))) (hw : Writes s w) (hb : Tests s b)
    (t : ∀ x, Transcript (publicBits P (m x) (w x).length)) (ht : Writes s (fun x => List.ofFn (t x)))
    (paths : ∀ x, Transcript (copies P (m x) (w x).length * pathLength P (m x) (w x).length))
    (hp : Writes s (fun x => List.ofFn (paths x))) :
    Tests s (fun x => allPaths P (m x) (a x) (w x) (b x) (t x) (paths x)) := by
  let r := fun x => copies P (m x) (w x).length
  have k := copies_size P hm hw.length
  have l := path_size P hm hw.length
  have c := (parameters hw.length).2.2.1
  have idx := Counts.column s r
  have tape := Writes.subrow (m := fun z : Rows r => r z.1) (c.row r)
    (bits := fun z => t z.1) (ht.row r) (fun z => z.2) idx
  have proof := Writes.subrow (m := fun z : Rows r => r z.1) (l.row r)
    (bits := fun z => paths z.1) (hp.row r) (fun z => z.2) idx
  exact Tests.allBits k (fun x i => pathOK P (m x) (a x) (w x) (b x)
    (readTable (t x) i) (readTable (paths x) i))
    (path_writer P (hm.row r) (fun z => a z.1) (ha.row r) (hw.row r) (hb.row r) _ tape _ proof)

theorem matrix_writer (hm : Counts s m) (hw : Writes s w) (hb : Tests s b)
    (t : ∀ x, Transcript (publicBits P (m x) (w x).length)) (ht : Writes s (fun x => List.ofFn (t x)))
    (u : ∀ x, Transcript (proverBits P (m x) (w x).length)) (hu : Writes s (fun x => List.ofFn (u x)))
    (v : ∀ x, Transcript (refuterBits P (m x))) (hv : Writes s (fun x => List.ofFn (v x))) :
    Tests s (fun x => matrix P (m x) (w x) (b x) (t x) (u x) (v x)) := by
  let k := fun x => copies P (m x) (w x).length * pathLength P (m x) (w x).length
  let d := fun x => P.proofSize.eval (m x)
  let row := fun x => readPair (m := P.length (m x)) (n := d x + k x) (u x)
  have sizes := (hm.add (Counts.constant s 1)).mul (hm.eval P.advice)
  obtain ⟨ha,hs⟩ := Writes.blocks (n := fun x => d x + k x) (bits := u) sizes hu
  obtain ⟨he,hp⟩ := Writes.blocks (n := k) (bits := fun x => (row x).2) (hm.eval P.proofSize) hs
  have first := P.check_writer hm (fun x => (row x).1) ha hw hb _ he
  have rest := all_writer P hm (fun x => (row x).1) ha hw hb t ht _ hp
  exact (first.and rest).and (challenge_writer P hm (fun x => (row x).1) ha v hv)

theorem matrix_clock (cap : Polynomial Nat) : MatrixClock P cap.eval := by
  let n := (Writes.input (id : List Bool → List Bool)).length
  have m := n.eval cap
  have c := copies_size P m n
  have d := m.eval P.proofSize
  have len := (m.add (Counts.constant _ 1)).mul (m.eval P.advice)
  refine ⟨c.mul (parameters n).2.2.1,len.add (d.add (c.mul (path_size P m n))),
    (m.add (Counts.constant _ 1)).add (d.add d),?_⟩
  let src := encoded P cap.eval
  obtain ⟨hw,tail⟩ := TodaExistential.Timed.read_frame (s := src) (w := Sigma.fst)
    (r := fun z => z.2.1 :: frame (List.ofFn z.2.2.1)
      (frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2))) (Writes.input src)
  obtain ⟨ht,left⟩ := TodaExistential.Timed.read_frame (s := src) (w := fun z => List.ofFn z.2.2.1)
    (r := fun z => frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2))
    (tail.drop (Counts.constant src 1))
  obtain ⟨hu,hv⟩ := TodaExistential.Timed.read_frame (s := src) (w := fun z => List.ofFn z.2.2.2.1)
    (r := fun z => List.ofFn z.2.2.2.2) left
  exact matrix_writer P (hw.length.eval cap) hw tail.head
    (fun z => z.2.2.1) ht (fun z => z.2.2.2.1) hu (fun z => z.2.2.2.2) hv

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
