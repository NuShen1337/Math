import Theoretical.Inverse.NormalizedReading.NormalizedError
import Paper.Inverse.Calibration.ReadTests
import Theoretical.Inverse.Cells.MarkCharges

/-! # A single axis frame, unitary tuple and family of test columns -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Gauge Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {V W J : Type} {F : Coeff} {z : ℝ}

theorem normalized_readback {L : J → Row V} {P : Table (Node L) (11*m)}
    (h : Fits F (setup L).control z P) (hm : 0 < m) (hz : 0 ≤ z) (ht : z ≤ 1/40) :
    ∃ Y : Decoded L m, Calibrated Y ∧
      ∀ j (g : Kind), (g=.rank → z=0) → (g=.separate → z ≤ 1/2^102) →
        let δ := (missing L P j:ℝ)/(11*m:ℕ)
        (∀ i, Estimate g (11*m) z δ (2*2^32) (spaces Y.axes i - P (mainAxis i))) ∧
        (∀ r, activeReader L j r → ∀ s, Estimate g (11*m) z δ (2^48)
          (onAxes (setup L) Y.maps Y.axes r s - P (mainPort r s))) ∧
        ∀ u, activeTest L j u → Estimate g (11*m) z δ (3*2^32)
          (plane (Y.test u) - P (testSite u)) := by
  obtain ⟨Y,hy,he⟩ := read_tests h (by linarith)
  have hd : 0 < 11*m := by omega
  refine ⟨Y,hy,fun j g hr hs => ?_⟩
  have hc a := he _ j (row_charge a P hz j)
  refine ⟨fun i => ?_,fun r ha s => ?_,fun u hu => ?_⟩
  · exact coefficient_estimate hd hz g hr hs (fun a h₁ => (hc a h₁).axis i) (by norm_num)
  · exact coefficient_estimate hd hz g hr hs (fun a h₁ => (hc a h₁).port r ha s) (by norm_num)
  · exact coefficient_estimate hd hz g hr hs (fun a h₁ => (hc a h₁).trial u hu) (by norm_num)

end BoundaryDomains.Compiler
