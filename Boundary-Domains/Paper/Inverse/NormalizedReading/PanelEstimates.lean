import Theoretical.Inverse.NormalizedReading.NormalizedError
import Paper.Inverse.Repair.CorrectedGrid
import Theoretical.Inverse.Cells.Movements
import Theoretical.Inverse.Cells.MarkCharges
import Paper.Inverse.Calibration.ReadTests

/-! # One set of repaired panels for all row and column comparisons -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Gauge Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {V W J : Type} {F : Coeff} {z : ℝ}

theorem panel_estimates {L : J → Row V} {P : Table (Node L) d} (hd : 0 < d)
    (h : Fits F (setup L).control z P) (hz : 0 ≤ z) (ht : z ≤ 1/40) :
    ∃ Q, Repairs (setup L).layout P z Q ∧
      ∀ j r, activeReader L j r →
      ∀ (g : Kind), (g=.rank → z=0) → (g=.separate → z ≤ 1/2^102) →
        let W := Q.panel (setup L).layout (.inl r)
        let δ := (missing L P j:ℝ)/d
        (∀ s t, Estimate g d z δ (14*2^16) (sector W s - sector W t)) ∧
        (∀ c ∈ contacts,
          Estimate g d z δ (52*2^16) (event (active W c.row) c.left false -
            event (active W c.column) c.right false) ∧
          Estimate g d z δ (118*2^16) (sign (active W c.row) c.left -
            sign (active W c.column) c.right)) ∧
        Estimate g d z δ (2304*2^16) (middle W * sign (active W .r₁) .fst +
          sign (active W .r₁) .fst * middle W) ∧
        Estimate g d z δ (256*2^16) (middle W * sign (active W .r₁) .snd -
          sign (active W .r₁) .snd * middle W) ∧
        Estimate g d z δ (14*2^16) (middle W * middle W - sector W .r₁) ∧
        (∀ s, Estimate g d z δ (2^32)
          (middle W * firstAxis W s - firstAxis W (!s) * middle W)) ∧
        ∀ s, Estimate g d z δ (2^32)
          (middle W * firstAxis W s * middle W - firstAxis W (!s)) := by
  have hp := layout_fits h
  obtain ⟨Q,hq⟩ := choose_repairs hp (by linarith)
  refine ⟨Q,hq,fun j r ha g hr hs => ?_⟩
  let W := Q.panel (setup L).layout (.inl r)
  have hh a : Related (localAllowance a d z hz (missing L P j)) W :=
    hq.related hp ((row_charge a P hz j).reader ha)
  refine ⟨fun s t => ?_,fun c hc => ⟨?_,?_⟩,?_,?_,?_,fun s => ?_,fun s => ?_⟩
  · exact coefficient_estimate hd hz g hr hs (fun a _ => (hh a).corners s t) (by norm_num)
  · exact coefficient_estimate hd hz g hr hs (fun a _ => (hh a).positive hc) (by norm_num)
  · exact coefficient_estimate hd hz g hr hs (fun a _ => (hh a).change hc) (by norm_num)
  · simpa only [sub_neg_eq_add] using coefficient_estimate (L:=2304*2^16) hd hz g hr hs
      (fun a _ => (hh a).through_A) (by norm_num)
  · exact coefficient_estimate hd hz g hr hs (fun a _ => (hh a).through_B) (by norm_num)
  · exact coefficient_estimate hd hz g hr hs (fun a _ => (hh a).middle_square) (by norm_num)
  · exact coefficient_estimate hd hz g hr hs (fun a _ => (hh a).through_axis s) (by norm_num)
  · exact coefficient_estimate hd hz g hr hs (fun a _ => (hh a).swap s) (by norm_num)

end BoundaryDomains.Compiler
