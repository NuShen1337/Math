import Theoretical.Machines.Core.HistoryReplayModel

namespace NPOracle.BitOracleReplay

open BitOracleTime

variable (M : Machine)

def answersFrom (c : M.base.Cfg) : List Bool → List Bool
  | [] => []
  | x :: xs =>
    let tail := answersFrom (advance M c x) xs
    if (M.queryAt c).isSome then x :: tail else tail

def filtered {n : Nat} (input : List Bool) (x : Transcript n) :=
  answersFrom M (initial M input) (List.ofFn x)

/-- Missing low bits are zero. A speculative replay may have more calls
than the real execution, in which case only its first b answers matter. -/
def padded {n : Nat} (input : List Bool) (b : Nat) (x : Transcript n) : Transcript b :=
  fun i => (filtered M input x)[i.val]?.getD false

end NPOracle.BitOracleReplay
