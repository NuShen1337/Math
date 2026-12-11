import Theoretical.Machines.BitOracle.BitOracleReplayModel

namespace NPOracle.BitOracleReplay

open BitOracleTime

variable (M : Machine)

def guarded (O : List Bool → Prop) (input : List Bool) (n : Nat) : System n :=
  fun _ h =>
    let c := replay M input (List.ofFn h)
    (M.queryAt c).isSome = true ∧ O (query M c)

/-- A replay logs each issued call, including repeated and empty queries. -/
def callsFrom (c : M.base.Cfg) : List Bool → List (List Bool)
  | [] => []
  | b :: bs => (M.queryAt c).toList ++ callsFrom (advance M c b) bs

noncomputable def replies (O : List Bool → Prop) (input : List Bool) (n : Nat) :=
  List.ofFn (run (guarded M O input n))

noncomputable def actualCalls (O : List Bool → Prop) (input : List Bool) (n : Nat) :=
  callsFrom M (initial M input) (replies M O input n)

end NPOracle.BitOracleReplay
