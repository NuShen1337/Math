import Theoretical.Hierarchy.Toda.TodaVoteModel

namespace NPOracle.TodaVote

/-- The residue is in [0,2^b]. Its top bit detects the endpoint.
For b = 0 there is only one tape and no lower bit to inspect. -/
def read (n : Nat) : Nat → Bool
  | 0 => n.testBit 0
  | b+1 => n.testBit (b+1) || n.testBit b

end NPOracle.TodaVote
