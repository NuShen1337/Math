import Theoretical.Witness.RelativeEnumerationModel
import Theoretical.Witness.RelativeTrial

namespace NPOracle.OracleDiagonal.Relative

theorem covers : Function.Surjective enumerate := by
  intro M
  let d : Description := (M.code,M.verifier.code,M.verifier.clock.toFinsupp.coeff,
    M.clock.toFinsupp.coeff,M.coins.toFinsupp.coeff)
  refine ⟨Encodable.encode d,?_⟩
  rw [enumerate,Encodable.encodek]
  rfl

theorem infinitely_many_failures :
    ∃ O : Oracle, ∀ M : Machine, ∀ floor, ∃ q ≥ floor,
      M.trial.success q O < 2/3 := by
  obtain ⟨O,h⟩ := defeat (fun n => (enumerate n).trial)
  refine ⟨O,fun M => ?_⟩
  obtain ⟨n,rfl⟩ := covers M
  exact h n

theorem outside : ∃ O : Oracle, ¬InSingleBatch O (language O) := by
  obtain ⟨O,h⟩ := infinitely_many_failures
  refine ⟨O,?_⟩
  rintro ⟨M,good⟩
  obtain ⟨q,_,bad⟩ := h M 0
  apply bad.not_ge
  have hq := good (List.replicate q true)
  unfold Trial.output language at hq
  rw [List.length_replicate] at hq
  exact hq

end NPOracle.OracleDiagonal.Relative
