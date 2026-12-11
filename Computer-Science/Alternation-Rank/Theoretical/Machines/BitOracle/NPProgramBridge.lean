import Theoretical.Machines.BitOracle.NPProgramBridgeModel
import Theoretical.Hierarchy.Advice.UniformSATCheck
import Theoretical.Hierarchy.Toda.TodaGateWriter
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks TodaExistential.Timed RawSATBatch SATQueryCertificate

namespace OracleMachine

variable {A : Type} (s : A → List Bool) (M : A → OracleMachine)

abbrev Past := Σ a, Σ i : Fin (M a).q, History i

/-- The unary index also gives the exact length of the following history. -/
private theorem fits (T : Timed s M) (S : Generator) :
    ∃ width, Counts s width ∧ ∀ a i h, (S.generate ((M a).ask i h)).length ≤ width a := by
  let body := fun z : Past M => List.ofFn z.2.2 ++ s z.1
  let tag := fun z : Past M => (z,z.2.1.val)
  let t := fun z => indexedWord body (tag z)
  have hb : Writes t body := (Writes.input body).liftIndex.reindex tag
  have hi : Counts t (fun z => z.2.1.val) := (Counts.index body).reindex tag
  have hs : Writes t (fun z => s z.1) := by
    refine (hb.drop hi).eq fun z => ?_
    simp [body]
  have hh : Writes t (fun z => List.ofFn z.2.2) := by
    refine (hb.take hi).eq fun z => ?_
    simp [body]
  have hw := T.ask (fun z : Past M => z.1) (fun z => z.2.1) (fun z => z.2.2) hs hi hh
  obtain ⟨p,hp⟩ := (hw.after ⟨S,fun _ => rfl⟩ : Writes t
    (fun z => S.generate ((M z.1).ask z.2.1 z.2.2))).length.bound
  refine ⟨_,(((T.q.add (Counts.constant s 1)).add T.q).add (Writes.input s).length).eval p,
    fun a i h => (hp ⟨a,i,h⟩).trans (nat_polynomial_eval_monotone p ?_)⟩
  simp only [t,indexedWord,body,tag,List.length_append,ThresholdEncoding.unary_length,List.length_ofFn]
  omega

theorem uniform {L : List Bool → Prop} (np : InNP L) (T : Timed s M) :
    ∃ (S : Generator) (width : A → Nat), Uniform s (fun a => (M a).compile S (width a)) ∧
      ∀ a, ((M a).compile S (width a)).system = (M a).system L := by
  obtain ⟨S,red⟩ := sat_reduction np
  obtain ⟨width,count,le⟩ := fits s M T S
  refine ⟨S,width,⟨T.q,count,T.signs,T.output,?_⟩,?_⟩
  · intro X t u i h y hs hi hh hy
    have hw := T.ask u i h hs hi hh
    exact SATPorts.padded_writer (hw.after ⟨S,fun _ => rfl⟩) y hy
      (fun x => le (u x) (i x) (h x))
  · intro a
    funext i h
    classical
    apply propext
    change (∃ y, (paddedCircuit (width a) (S.generate ((M a).ask i h))).eval y = true) ↔
      L ((M a).ask i h)
    rw [← red, ← BatchAdvice.circuit_sat_bit_true, padded_circuit_sat_bit _ _ (le a i h),
      answerBit, decide_eq_true_eq]

end OracleMachine
end NPOracle.RankTruncation
