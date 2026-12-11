import Theoretical.Witness.WitnessBreakpointCount

namespace NPOracle.WitnessBreakpoint.Rotation

theorem budget (r : Rotation) :
    (r.m = r.a → r.count = r.a-r.d) ∧
    (r.m = r.a+1 → r.count ≤ r.a+1-r.d) := by
  have span := r.span
  have offset := r.offset
  unfold count lo hi mid
  omega

end NPOracle.WitnessBreakpoint.Rotation
