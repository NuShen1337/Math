import Theoretical.Hierarchy.Advice.UniformParityBlocksModel
import Theoretical.Hierarchy.Advice.AdviceTable

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks PaddedBatch

private def leading (l : List Bool) := (indexOnes.apply false (l.map Bool.not)).length

private theorem address_eq (m : Nat) (x : Transcript (m+1)) :
    (List.ofFn x).drop (leading (List.ofFn x)+1) = (Decode.address m x).val := by
  induction m with
  | zero =>
    rw [List.ofFn_succ]
    cases e : x 0 <;> rfl
  | succ m ih =>
    rw [List.ofFn_succ,Decode.address]
    let t := List.ofFn (fun i : Fin (m+1) => x i.succ)
    cases e : x 0 with
    | false =>
      have len : leading (false :: t) = leading t + 1 := rfl
      rw [len]
      exact ih (Fin.tail x)
    | true =>
      have len : leading (true :: t) = 0 := congrArg List.length (first_ones 0 (t.map Bool.not))
      rw [len]
      rfl

variable {X : Type} {s : X → List Bool} {m : X → Nat}

theorem address_writer (hm : Counts s m) (x : ∀ a, Transcript (m a+1))
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Writes s (fun a => (Decode.address (m a) (x a)).val) := by
  let k := fun a => m a+1
  have n := hm.add (Counts.constant s 1)
  have flip := (Tests.digit (f := fun z : Rows k => x z.1) (hx.row k)
    (fun z => z.2) (Counts.column s k)).not
  have neg : Writes s (fun a => (List.ofFn (x a)).map Bool.not) :=
    (Writes.digits n (fun a i => !x a i) flip).eq fun a => by rw [List.map_ofFn]; rfl
  exact (hx.drop (neg.ones.add (Counts.constant s 1))).eq fun a => address_eq _ _

theorem challenge_writer (P : AdviceTable) (hm : Counts s m)
    (a : ∀ x, P.RowsAt (m x)) (ha : Writes s (fun x => List.ofFn (a x)))
    (v : ∀ x, Transcript (refuterBits P (m x))) (hv : Writes s (fun x => List.ofFn (v x))) :
    Tests s (fun x => noConflict P (m x) (a x) (v x)) := by
  let d := fun x => P.proofSize.eval (m x)
  let z := fun x => readPair (m := m x+1) (n := d x+d x) (v x)
  have hd := hm.eval P.proofSize
  obtain ⟨addr,ev⟩ := Writes.blocks (n := fun x => d x+d x) (bits := v) (hm.add (Counts.constant s 1)) hv
  obtain ⟨yes,no⟩ := Writes.blocks (n := d) (bits := fun x => (z x).2) hd ev
  have w := address_writer hm (fun x => (z x).1) addr
  exact ((P.check_writer hm a ha w (Tests.fixed _ true) _ yes).and
    (P.check_writer hm a ha w (Tests.fixed _ false) _ no)).not

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
