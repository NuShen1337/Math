import Theoretical.Hierarchy.Advice.PublicProofModel
import Theoretical.Hierarchy.Advice.AdviceTable

namespace NPOracle.TodaExistential.Timed

open BitEmit BitOracleTime SATQueryCertificate RawSATBatch AdaptiveSATBlocks

namespace ShiftBatch

variable (P : AdviceTable) (B : ShiftBatch)

open PaddedBatch

private theorem pack (k l : Nat) : Function.Surjective (@readPair k l) :=
  Decode.pair_onto (Decode.bits_onto k) (Decode.bits_onto l)

variable {P B} {L O : List Bool → Prop} {cap : Nat → Nat}

theorem simulated (red : B.Both O L) (fit : B.permitted cap)
    (ok : P.Correct O) (all : Covering P O) (w : List Bool) (b : Bool) :
    b = characteristic L w ↔ ∃ u, ∀ v, simulate P B cap b w u v = true := by
  let m := cap w.length
  let k := B.count w.length
  let d := P.proofSize.eval m
  rw [red w b]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := AdviceTable.exists_exact ok m
    obtain ⟨u,hu⟩ := pack (B.first w.length) (P.length m) (x,a)
    refine ⟨u,fun v => ?_⟩
    let right := readPair (m := B.second w.length) (n := k + k*d) v
    let data := readPair (m := k) (n := k*d) right.2
    simp only [simulate,hu]
    change (!certified P B m a w x right.1 data.1 data.2 || B.read w.length b data.1) = true
    cases e : certified P B m a w x right.1 data.1 data.2 with
    | false => rfl
    | true =>
      simp only [certified,List.all_eq_true,List.mem_ofFn] at e
      have eq : data.1 = fun i => characteristic O (B.ask w x right.1 i) := by
        funext i
        exact (ha _ (fit w x right.1 i) (data.1 i)).mp ⟨readTable data.2 i,e _ ⟨i,rfl⟩⟩
      rw [eq]
      exact hx right.1
  · rintro ⟨u,hu⟩
    let z := readPair (m := B.first w.length) (n := P.length m) u
    refine ⟨z.1,fun y => ?_⟩
    let r : Transcript k := fun i => characteristic O (B.ask w z.1 y i)
    choose proof good using fun i => all m z.2 (B.ask w z.1 y i) (fit w z.1 y i)
    have rows : Function.Surjective (@readTable k d) :=
      Decode.rows_onto k (Decode.bits_onto d)
    obtain ⟨table,ht⟩ := rows proof
    have hc : certified P B m z.2 w z.1 y r table = true := by
      simp only [certified,ht,List.all_eq_true,List.mem_ofFn]
      rintro _ ⟨i,rfl⟩
      exact good i
    obtain ⟨data,hd⟩ := pack k (k*d) (r,table)
    obtain ⟨v,hv⟩ := pack (B.second w.length) (k+k*d) (y,data)
    have h := hu v
    simp only [simulate,hv,hd] at h
    change (!certified P B m z.2 w z.1 y r table || B.read w.length b r) = true at h
    rw [hc] at h
    exact h

end ShiftBatch

end NPOracle.TodaExistential.Timed
