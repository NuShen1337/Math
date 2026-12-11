import Theoretical.Hierarchy.Advice.UniformParityCertificate
import Theoretical.Hierarchy.Advice.UniformSATCertificates

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

attribute [local irreducible] coins slots degreeBound

variable {X : Type} {s w : X → List Bool} {n m k : X → Nat} {b : X → Bool}
variable (P : AdviceTable)

theorem path_size (hm : Counts s m) (hn : Counts s n) :
    Counts s (fun x => pathLength P (m x) (n x)) := by
  have r := (parameters hn).2.2.2.1
  exact r.add (r.mul (hm.eval P.proofSize))

theorem copies_size (hm : Counts s m) (hn : Counts s n) :
    Counts s (fun x => copies P (m x) (n x)) :=
  ((((hm.add (Counts.constant s 1)).mul (hm.eval P.advice)).add hn).add (Counts.constant s 2))

theorem path_writer (hm : Counts s m) (a : ∀ x, P.RowsAt (m x))
    (ha : Writes s (fun x => List.ofFn (a x))) (hw : Writes s w) (hb : Tests s b)
    (t : ∀ x, Transcript (coins (w x).length)) (ht : Writes s (fun x => List.ofFn (t x)))
    (paths : ∀ x, Path P (m x) (w x).length)
    (hp : Writes s (fun x => List.ofFn (paths x))) :
    Tests s (fun x => pathOK P (m x) (a x) (w x) (b x) (t x) (paths x)) := by
  let r := fun x => slots (w x).length
  let d := fun x => readPair (m := r x) (n := r x * P.proofSize.eval (m x)) (paths x)
  have hr := (parameters hw.length).2.2.2.1
  obtain ⟨bits,ev⟩ := Writes.blocks (n := fun x => r x * P.proofSize.eval (m x)) (bits := paths) hr hp
  have result := responses hw t ht hb (fun x => (d x).1) bits
  have pos := Counts.column s r
  have ans := Tests.digit (f := fun z : Rows r => (d z.1).1) (bits.row r) (fun z => z.2) pos
  have witness := Writes.subrow (m := fun z : Rows r => r z.1) ((hm.eval P.proofSize).row r)
    (bits := fun z => (d z.1).2) (ev.row r) (fun z => z.2) pos
  have check := P.check_writer (hm.row r) (fun z => a z.1) (ha.row r) (queries hw t ht) ans
    (fun z => readTable (d z.1).2 z.2) witness
  exact result.and (Tests.allBits hr (fun x i => P.check (m x) (a x) (query (w x) (t x) i)
    ((d x).1 i) (readTable (d x).2 i)) check)

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
