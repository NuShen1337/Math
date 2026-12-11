import Theoretical.Rank.RankOracleTime
import Theoretical.Rank.RankComplexity
import Theoretical.Tiling.TilingCompilationCleanTM
import Theoretical.Machines.BitOracle.BitMachineCompose

namespace NPOracle.BitOracleTime

open Turing GridTiling ThresholdEncoding

theorem global_rank_value {raw : List Bool} {I : GlobalRankEncoding.Instance}
    (read : GlobalRankEncoding.readInstance raw = some I) :
    readNat (globalRankBits raw) =
      (GlobalRankEncoding.exactValueProgram raw).eval (characteristic GlobalRankEncoding.Language) := by
  let n := (GlobalRankEncoding.exactValueProgram raw).eval (characteristic GlobalRankEncoding.Language)
  have small : n < 2 ^ I.queries := Nat.size_le.mp (GlobalRankEncoding.exactValueProgram_spec read).2.1
  have toNat (width : Nat) (fits : n < 2 ^ width) :
      readNat (List.ofFn (binaryTranscript width n)) = n := by
    rw [readNat_ofFn,binaryValue_encode,Nat.mod_eq_of_lt fits]
  unfold globalRankBits
  apply toNat
  simpa only [read,Option.map_some,Option.getD_some] using small

theorem global_rank_reply_length {raw : List Bool} {I : GlobalRankEncoding.Instance}
    (read : GlobalRankEncoding.readInstance raw = some I) : (globalRankBits raw).length = I.queries := by
  simp [globalRankBits,read]

/-- The standard tiling reduction always produces a well-formed
structural-rank query, for both answers of the simulated NEXP₂ oracle. -/
theorem global_rank_one_value_call (language : List Bool → Prop) (member : NondeterministicTime.NEXP₂ language) :
    ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ raw, ∃ I, GlobalRankEncoding.readInstance (f raw) = some I ∧
        (language raw ↔ I.threshold ≤ readNat (globalRankBits (f raw))) := by
  obtain ⟨p,M,accepts⟩ := member
  obtain ⟨header,f,⟨F⟩,correct⟩ := NondeterministicTime.machine_tiling M p
  obtain ⟨⟨G⟩,equiv⟩ := TilingCompilationCleanTM.polynomial_reduction
  refine ⟨fun raw => reduceTilingGlobal (f raw), ⟨BitMachineCompose.polynomialComposition F G⟩, fun raw => ?_⟩
  obtain ⟨⟨side,decoded⟩,computed⟩ := correct raw
  let I := globalTilingInstance ({header with side := side} : TilingInput).grid
  have read : GlobalRankEncoding.readInstance (reduceTilingGlobal (f raw)) = some I := by
    simp only [reduceTilingGlobal,decoded,encodeGlobalTiling,GlobalRankEncoding.readInstance_encode,I]
  refine ⟨I,read,(accepts raw).trans (computed.trans ((equiv _).symm.trans ?_))⟩
  rw [global_rank_value read]
  exact GlobalRankEncoding.language_iff_exactValue read

end NPOracle.BitOracleTime
