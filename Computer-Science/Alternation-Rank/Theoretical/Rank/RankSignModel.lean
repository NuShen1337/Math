import Theoretical.Rank.ActualRankEncodingModel

namespace NPOracle.RankSign

def replace {n : Nat} (x : Transcript n) (j : Fin n) (bit : Bool) : Transcript n :=
  Function.update x j bit

/-- A rising output at a single-coordinate change requires a positive
edge, and a falling output requires a negative edge. -/
def allowed (positive negative low high : Bool) : Bool :=
  CertificateVerifier.implies (!low && high) positive &&
    CertificateVerifier.implies (low && !high) negative

def coordinateTest {n : Nat} (C : BooleanCircuit n) (j : Fin n) (positive negative : Bool)
    (x : Transcript n) : Bool :=
  allowed positive negative (C.eval (replace x j false)) (C.eval (replace x j true))

def scanCoordinate {n : Nat} (C : BooleanCircuit n) (j : Fin n) (positive negative : Bool) : Bool :=
  (List.finRange (2 ^ n)).all fun a => coordinateTest C j positive negative (binaryTranscript n a.val)

def allCoordinates (I : ActualRankEncoding.Instance) : Bool :=
  (List.finRange I.queries).all fun i =>
    (List.finRange i.val).all fun j =>
      scanCoordinate (I.localCircuit i) j (I.signs.positive i j) (I.signs.negative i j)

end NPOracle.RankSign
