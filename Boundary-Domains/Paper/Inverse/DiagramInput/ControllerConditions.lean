import Paper.Inverse.DiagramInput.SeriesAccounts
import Paper.Inverse.GamesInput.FailureBound
import Paper.Inverse.GamesInput.SupplyGame
import Theoretical.Inverse.GraphWords.GraphPrinter
import Theoretical.Inverse.ContestWords.ContestPrinter
import Theoretical.Inverse.ArenaTransfer.HaltingContests

/-! # Realizing the three controller hypotheses on one schedule -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Effective Counter Filter
open scoped Classical

/-- Fix the printer before the coefficient field, dimension, positive
tolerance or tracial product. Repair stays in the field being charged. -/
theorem graph_conditions {L : ℕ → Graph} (hl : Run Zero L) (hs : ∀ i, 0 < (L i).n) :
    ∃ p T, Run Zero T ∧ GraphPrint (printer p) T L ∧
      (∀ (F : Coeff) (d : ℕ), 0 < d → ∃ (D : Scale (Square d)) (S : Subring (Square d)),
        D.tr = matrixTr d ∧ (∀ X : Square d, D.rk X = (X.rank:ℝ)/d) ∧
        (∀ X, X ∈ S ↔ Entries F X) ∧ Payment.Closed D S ∧ Repairs D S ∧
        Reads D S (convert true (printer p)) T (density F L)) ∧
      (∀ F, Supplies F (convert true (printer p)) T (density F L) 0) ∧
      (∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
        ∃ D : Scale (Tracial.Product w), (∀ A, D.tr A = (Tracial.tau w A).re) ∧
          Repairs D ⊤ ∧ Reads D ⊤ (convert true (printer p)) T (capacity L)) ∧
      ∀ s : ℝ, 0 < s → Supplies .complex (convert true (printer p)) T (capacity L) s := by
  obtain ⟨p, T, ht, hp⟩ := graph_printer hl hs
  refine ⟨p, T, ht, hp, ?_, hp.strict_supply, ?_, fun _ h => hp.soft_supply h⟩
  · intro F d hd
    obtain ⟨D, htr, hr⟩ := matrix_model hd
    obtain ⟨S, hc, hu, he⟩ := repair_subring D F
    exact ⟨D, S, htr, hr, he, hc, hu, hp.finite htr he⟩
  · intro w hw
    obtain ⟨D, htr, _⟩ := factor_model (Tracial.fixed_factor w hw)
    exact ⟨D, htr, repairs_top D, hp.product hw htr⟩

/-- The finite game tape is computed from the machine indices. Its
construction needs neither an oracle for the outcomes nor a choice of field. -/
theorem contest_conditions {f : ℕ → ℕ} (g : MIPHalting) (hf : Run Zero f) :
    ∃ L : ℕ → Contest, ∃ p T, Run Zero T ∧ GamePrint (printer p) T L ∧
      (∀ i, (L i).Decides (decide (Halt (f i)))) ∧
      (∀ i, (i+2)^3*(T i+1) ≤ T (i+1)) ∧
      let u := payments L (fun i => decide (Halt (f i)))
      (∀ (F : Coeff) (d : ℕ), 0 < d → ∃ (D : Scale (Square d)) (S : Subring (Square d)),
        D.tr = matrixTr d ∧ (∀ X : Square d, D.rk X = (X.rank:ℝ)/d) ∧
        (∀ X, X ∈ S ↔ Entries F X) ∧ Payment.Closed D S ∧ Repairs D S ∧
        Reads D S (convert false (printer p)) T u) ∧
      ∀ F, Supplies F (convert false (printer p)) T u 0 := by
  obtain ⟨L, hL, h⟩ := halting_contests g hf
  obtain ⟨p, T, ht, hp, hsep⟩ := contest_printer hL
  refine ⟨L, p, T, ht, hp, h, hsep, ?_, hp.supply h⟩
  intro F d hd
  obtain ⟨D, htr, hr⟩ := matrix_model hd
  obtain ⟨S, hc, hu, he⟩ := repair_subring D F
  exact ⟨D, S, htr, hr, he, hc, hu, hp.finite h hd htr S⟩

end BoundaryDomains.Controller
