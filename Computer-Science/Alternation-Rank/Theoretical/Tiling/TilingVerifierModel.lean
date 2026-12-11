import Theoretical.Tiling.TilingExecutableModel
import Theoretical.Witness.FinalOutputModel

namespace NPOracle

namespace FinalOutput

variable {n : Nat}

def extendSigns (G : CertificateVerifier.Signs n) : CertificateVerifier.Signs (n + 1) where
  positive i := Fin.lastCases (fun _ => true) G.positive i
  negative i := Fin.lastCases (fun _ => true) G.negative i

def certifiedBit (g : Transcript n → Bool) (v : Transcript (n + 1)) : Bool :=
  !out v || g (priorBits v)

end FinalOutput

namespace GridTiling

variable {w d k : Nat}

/-- Check a rank witness for the compiled structural tiling instance. -/
def checkStructural (T : Instance w d) (v : Fin (k + 1) → RecordBits w d) : Bool :=
  CertificateVerifier.check (compileSigns (standardLayout w d)) (compiledOutput T) (fun _ => true) v

/-- Check a rank witness when the output is required to be the last reply. -/
def checkLastBit (T : Instance w d) (v : Fin (k + 1) → Transcript (queryCount w d + 1)) : Bool :=
  CertificateVerifier.check (FinalOutput.extendSigns (compileSigns (standardLayout w d)))
    FinalOutput.out (FinalOutput.certifiedBit (compiledOutput T)) v

end GridTiling

end NPOracle
