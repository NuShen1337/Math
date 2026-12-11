import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel

namespace NPOracle.NegativePulse

def output {n : Nat} (f : Transcript n → Bool) (x : Transcript (n+2)) : Bool :=
  let p := AdaptiveSATBlocks.readPair (m := n) (n := 2) x
  f p.1 && !p.2 0 && p.2 1

end NPOracle.NegativePulse
