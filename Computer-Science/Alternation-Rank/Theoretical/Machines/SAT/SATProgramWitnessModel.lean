import Theoretical.Machines.SAT.SATProgramRankModel

namespace NPOracle.SATQueryCertificate.ProgramRank

open ThresholdEncoding

/-- The ordinary circuit verifier can check the shape of the certificate
after every local question is given the constant answer `true`. The
signed compatibility conditions, final output, and threshold are kept. -/
def witnessShape (I : Instance) : ActualRankEncoding.Instance :=
  ⟨I.queries,I.signs,fun i => BooleanCircuit.constant i.val true,I.outputCircuit,I.threshold⟩

def certifyRows (G : Generator) (I : Instance) (witness : List Bool) : Prop :=
  ∀ a : Fin (I.threshold+1), Certified (system G I) (readTable witness a)

end NPOracle.SATQueryCertificate.ProgramRank
