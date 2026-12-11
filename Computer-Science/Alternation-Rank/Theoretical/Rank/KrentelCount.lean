import Theoretical.Rank.KrentelFormula
import Theoretical.Rank.KrentelCircuitEmit
import Theoretical.Rank.KrentelClass
import Paper.NegativeRawDirect
import Theoretical.Machines.BitOracle.BitOracleCount

namespace NPOracle.Krentel

open BitEmit TodaExistential.Timed SATQueryCertificate NegativeRaw BinaryResidue
open EmptyIndependent (empty)

private theorem transport {n m r : Nat} (f : Transcript n → Bool) (g : Transcript m → Bool)
    (eq : n = m) (eval : ∀ i, f (binaryTranscript n i) = g (binaryTranscript m i))
    (rank : IsRank (empty m) g (topSystem _) r) :
    IsRank (empty n) f (topSystem _) r := by
  subst m
  have h : f = g := by
    funext x
    simpa only [encode_binaryValue] using eval (binaryValue x)
  rw [h]
  exact rank

theorem decode_circuit {n r : Nat} (C : BooleanCircuit n)
    (rank : IsRank (empty n) C.eval (topSystem _) r) :
    BitOracleCount.decode (EmptyRaw.exactBits (encodeParityCircuit ⟨n,C⟩)) = r := by
  let w := encodeParityCircuit ⟨n,C⟩
  let bits := EmptyRaw.exactBits w
  have read := read_parity_circuit_encode ⟨n,C⟩
  have hr := transport (D0.eval w) C.eval (arity_of_read read) (word0 read) rank
  have raw := ((EmptyRaw.exactBits_iff w bits).mp rfl).2
  have he : BitOracleCount.decode bits = ThresholdEncoding.readNat bits := by
    simpa [ThresholdEncoding.readNat] using BitOracleCount.decode_transcript bits.get
  exact he.trans (Nat.le_antisymm (hr.2 _ raw.1) (raw.2 _ hr.1))

theorem count_queries {k : List Bool → Nat} {K : List Bool → Prop}
    (np : InNP K) (hk : Counts id k) (u : ∀ w, Fin (k w) → List Bool)
    (hu : Writes (rowInput id k) (fun z => u z.1 z.2)) :
    ∃ G : Generator, ∀ w, BitOracleCount.decode (EmptyRaw.exactBits (G.generate w)) =
      2 * eventCount (Fin (k w)) (fun i => K (u w i)) := by
  classical
  obtain ⟨n,V,F,hn,hF,eval,yes⟩ := formula_array np hk u hu
  obtain ⟨G,hG⟩ := KrentelCircuit.emit hk hn F hF
  refine ⟨G,fun w => ?_⟩
  change BitOracleCount.decode (EmptyRaw.exactBits (G.generate (id w))) = _
  rw [hG,decode_circuit _ (KrentelCircuit.rank (F w) (V w) (eval w))]
  unfold KrentelLayers.sat eventCount
  congr 2
  ext i
  simp [yes w i]

end NPOracle.Krentel
