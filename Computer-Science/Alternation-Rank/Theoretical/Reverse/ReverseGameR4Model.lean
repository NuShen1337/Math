import Theoretical.Reverse.ReverseGameComplexityModel
import Theoretical.Machines.Core.HistoryReplayModel
import Theoretical.Rank.KrentelTraceModel

namespace NPOracle.ReverseGame

open Polynomial ThresholdEncoding SATQueryCertificate BitEmit BitOracleTime BitOracleReplay

/-- Padded query word `(x, k)` of uniform length `2 * x.length + t + 3 ≥ t + 2` for fixed `x`. -/
def thresholdQueryWord (t : Nat) (x : List Bool) (k : Transcript t) : List Bool :=
  frame x (List.ofFn k ++ [false, false])

/-- Padded threshold language for an `FP^{NEXP₂}` machine `M` with oracle `L` and clock `time`. -/
def thresholdLang (M : Machine) (L : List Bool → Prop) (time : Polynomial Nat)
    (w : List Bool) : Prop :=
  ∃ (x : List Bool) (k : Transcript (time.eval x.length)),
    w = thresholdQueryWord (time.eval x.length) x k ∧
    ∃ v : Transcript (time.eval x.length),
      Certified (guarded M L x (time.eval x.length)) v ∧
      binaryValue k ≤ binaryValue v

/-- `(t + 1)`-bit padded threshold language for a `P^{NEXP₂}` machine `M`.
Encodes `u(v) = 2 * binaryValue v + (if y(x, v) then 0 else 1)` so `u(v*) + 1` is odd
iff the true output bit `y(x, v*)` is `true`. -/
def bitThresholdLang (M : Machine) (L : List Bool → Prop) (time : Polynomial Nat)
    (w : List Bool) : Prop :=
  ∃ (x : List Bool) (k : Transcript (time.eval x.length + 1)),
    w = thresholdQueryWord (time.eval x.length + 1) x k ∧
    ∃ v : Transcript (time.eval x.length),
      Certified (guarded M L x (time.eval x.length)) v ∧
      binaryValue k ≤ 2 * binaryValue v +
        (if (((replay M x (List.ofFn v)).stk M.base.k₁).map M.outputAlphabet).headD false
         then 0 else 1)

end NPOracle.ReverseGame
