import Paper.Foundations.RealInput.RealOrder
import Theoretical.Inverse.SeriesDegrees.OneSeriesTotal
import Paper.Foundations.Safe.JumpReadout
import Theoretical.Foundations.FiniteTest.EncodeOrder

/-! # The strict reading of the series graph computes the halting set -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

open FiniteTest

theorem series_strict (hm : MIPHalting) (hr : RealInput.Ordinary) (hl : Run Zero L)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) (ht : Run Zero T)
    (hs : OneSeries U.G m ρ T L) :
    Reads X U.A ↔ Run X jump := by
  have eq : U.A = onSeries m ρ T L Graph.A := hs.exactValue.analytic
  have q := RealInput.finite_order hr
  constructor
  · intro h
    rw [eq] at h
    exact (strict_iff_jump hm q).mp
      (from_left ht hl hc hs strict_range (strict_lower q).lift (series_total h))
  · intro hx
    exact (measure_strict q hx).at_input U

end BoundaryDomains.Effective
