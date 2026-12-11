import Theoretical.Tiling.TilingEncodingModel
import Theoretical.Tiling.TilingShallow
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.GridTiling

variable {w d : Nat}

theorem encodedTiling_correct (T : Instance w d) (lastBit : Bool) :
    ThresholdEncoding.Language (encodedTiling T lastBit) ↔ FullTiling T := by
  rw [encodedTiling, ThresholdEncoding.encoded_iff]
  cases lastBit
  · exact (Shallow.output_rank_thresholds T).1
  · exact (Shallow.output_rank_thresholds T).2

theorem encodedTiling_length (T : Instance w d) (lastBit : Bool) :
    let q := queryCount w d
    (encodedTiling T lastBit).length ≤
      q + 2 + 2 * (q * q) + (5 + q) * Shallow.outputSizeBound w d + (w + w + 2) := by
  have hlen := ThresholdEncoding.instance_length (thresholdInstance T lastBit)
  have hformula := Nat.mul_le_mul_left (5 + queryCount w d) (Shallow.output_bounds T).1
  have hsize : (2 * (T.side * T.side)).size ≤ w + w + 2 := Nat.size_le.mpr (tilingThreshold_fits T)
  dsimp only [thresholdInstance] at hlen
  dsimp only [encodedTiling, thresholdInstance]
  omega

end NPOracle.GridTiling
