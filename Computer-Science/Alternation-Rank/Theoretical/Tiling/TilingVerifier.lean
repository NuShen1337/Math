import Theoretical.Tiling.TilingVerifierModel
import Theoretical.Tiling.TilingExecutable
import Paper.CertificateVerifier

namespace NPOracle

namespace FinalOutput

variable {n : Nat}

theorem extendSigns_graph (G : CertificateVerifier.Signs n) : (extendSigns G).graph = graph G.graph := by
  unfold graph CertificateVerifier.Signs.graph
  congr 1 <;> funext i j <;> induction i using Fin.lastCases <;>
    simp [extendSigns]

theorem certifiedBit_correct (g : Transcript n → Bool) (v : Transcript (n + 1)) :
    certifiedBit g v = true ↔ Certified (actual g) v := by
  rw [appended_certified]
  cases h : out v <;> simp [certifiedBit, h]

end FinalOutput

namespace GridTiling

variable {w d : Nat}

theorem compiled_verifier_thresholds (T : Instance w d) :
    let k := 2 * (T.side * T.side)
    ((∃ v : Fin (k + 1) → RecordBits w d, checkStructural T v = true) ↔ FullTiling T) ∧
    ((∃ v : Fin (k + 1) → Transcript (queryCount w d + 1), checkLastBit T v = true) ↔ FullTiling T) := by
  let G := compileSigns (standardLayout w d)
  let out := compiledOutput T
  have hstruct : Respects G.graph (topSystem (queryCount w d)) := fun _ _ _ _ _ => trivial
  have hcert (v : RecordBits w d) : true = true ↔ Certified (topSystem (queryCount w d)) v :=
    ⟨fun _ _ _ _ => trivial, fun _ => rfl⟩
  have hlast : Respects (FinalOutput.extendSigns G).graph (FinalOutput.actual out) := by
    rw [FinalOutput.extendSigns_graph]
    exact FinalOutput.actual_respects
  constructor
  · unfold checkStructural
    exact (CertificateVerifier.executable_threshold G out _ hstruct _ hcert).trans (compiled_thresholds T).1
  · unfold checkLastBit
    rw [CertificateVerifier.executable_threshold _ _ _ hlast _ (FinalOutput.certifiedBit_correct out),
      FinalOutput.extendSigns_graph]
    exact (compiled_thresholds T).2

end GridTiling

end NPOracle
