import Theoretical.Hierarchy.Toda.TodaEmitQuery
import Theoretical.Hierarchy.Toda.TodaWordWriter
import Theoretical.Machines.BitOracle.BitOracleCount

namespace NPOracle.TodaExistential.Timed

open BitEmit Quantifiers ThresholdEncoding Emit RawSATBatch BinaryResidue BitOracleTime
  BitOracleReplay BitOracleFinite BitOracleCount

variable {A : Type} {s : A → List Bool} {n g : A → Nat}

theorem Blocks.extended_shape (B : Blocks) (hn : Counts s n) (hg : Counts s g) :
    Shape s (fun a => Word.extend (g a) (B.instantiate (n a))) := by
  induction B with
  | done => exact .ex hg .done
  | existsBits p _ ih => exact .ex (hn.eval p) ih
  | forallBits p _ ih => exact .all (hn.eval p) ih

theorem read_frame {w r : A → List Bool}
    (h : Writes s (fun a => SATQueryCertificate.frame (w a) (r a))) : Writes s w ∧ Writes s r := by
  have hn : Counts s (fun a => (w a).length) :=
    (h.map (stream indexOnes false)).eq fun a => by
      rw [SATQueryCertificate.frame,List.append_assoc,first_ones]
  have data : Writes s (fun a => w a ++ r a) :=
    (h.map (stream BitStream.untag false)).eq fun a => by
      rw [SATQueryCertificate.frame,List.append_assoc,drop_index]
  exact ⟨(data.take hn).eq (fun _ => List.take_left),
    (data.drop hn).eq (fun _ => List.drop_append_length)⟩

namespace Description

variable (D : Description)

private def instanceAt (w : List Bool) := Word.fromCircuit (D.prefixAt w) (D.matrixAt w)

private theorem parsed (w : List Bool) :
    Word.parse D.depthBound (D.word w) = some (D.instanceAt w) := by
  have e : depth (D.instanceAt w).qs = D.depthBound := by
    change depth (Word.extend (D.matrixAt w).gateCount (D.prefixAt w)) = D.blocks.count + 1
    rw [Word.depth_extend,prefixAt,Blocks.depth_eq]
  rw [← e]
  exact Word.parse_encode _

theorem query_writer :
    ∃ G : SATQueryCertificate.Generator, ∀ (w : List Bool) (r : Transcript (D.coins.eval w.length)),
      G.generate (beforeInput w r) = D.query w r := by
  let T := Σ w : List Bool, Transcript (D.coins.eval w.length)
  let src := fun v : T => beforeInput v.1 v.2
  let I := fun v : T => D.instanceAt v.1
  obtain ⟨hw,hr⟩ := read_frame (s := src) (w := fun v => v.1) (r := fun v => List.ofFn v.2)
    (Writes.input src)
  have gates : Counts src (fun v => (D.matrixAt v.1).gateCount) := by
    simp only [gates_eval]
    exact hw.length.eval D.gates
  have shape : Shape src (fun v => (I v).qs) := D.blocks.extended_shape hw.length gates
  have body : Writes src (fun v => encodeFormula (I v).body) := by
    refine ((hw.map D.word_writer).drop shape.header.length).eq fun v => ?_
    exact List.drop_append_length
  have enough (v : T) : (coinOrder (I v).qs).width ≤ D.coins.eval v.1.length :=
    (Word.coins_sufficient (D.parsed v.1)).trans (D.coin_bound v.1)
  obtain ⟨G,hG⟩ := prefix_writer (I := I) (r := fun v => v.2) shape body hr enough
  refine ⟨G,fun w r => ?_⟩
  unfold query Word.reduce
  rw [D.parsed]
  have hk : (coinOrder (D.instanceAt w).qs).width ≤ D.coins.eval w.length := enough ⟨w,r⟩
  simp only [dite_eq_left hk]
  exact hG ⟨w,r⟩

end Description

theorem random_parity {L : List Bool → Prop} (hl : InPH L) :
    RandomQuery.RandomReduction L parityLanguage := by
  obtain ⟨D,hD⟩ := hl
  obtain ⟨G,hG⟩ := D.query_writer
  have parity (v : List Bool) : characteristic parityLanguage v = wordCircuitParity v := by
    rw [Bool.eq_iff_iff]
    unfold characteristic
    exact @decide_eq_true_iff (parityLanguage v) (Classical.propDecidable _)
  refine ⟨G,D.coins,fun w => ?_⟩
  simp only [hG, parity]
  exact D.query_error hD w

theorem ph_simulation {L : List Bool → Prop} (hl : InPH L)
    (h : EventuallyCount ∨ EventuallyBPPWithSAT parityLanguage) :
    BPPWithSAT L ∧ ThreeBlockTime.Defines true (characteristic L) ∧
      ThreeBlockTime.Defines false (characteristic L) :=
  parity_reduction L (random_parity hl) h

end NPOracle.TodaExistential.Timed
