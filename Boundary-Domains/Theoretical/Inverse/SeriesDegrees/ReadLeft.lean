import Theoretical.Inverse.SeriesDegrees.WeightedCalculus
import Theoretical.Inverse.SeriesDegrees.FullReadout
import Theoretical.Inverse.SeriesDegrees.SummableWeights

/-! # Recovering a uniformly lower semicomputable family from its weighted sum -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem from_left {u : Graph → ℝ} (ht : Run Zero T) (hl : Run Zero L)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) (hs : OneSeries U.G m ρ T L)
    (hu : ∀ G, 0 ≤ u G ∧ u G ≤ G.n)
    (h : Lists X (fun p : Graph × ℚ => (p.2:ℝ) < u p.1))
    (hx : Reads X (∑' i, paymentWeight ρ T L i * u (L i))) : Measures X u := by
  have hw : Run X (coefficient ρ T L) := (coefficient_run ht hl).lift
  apply uniform_graphs hl hc hu
  apply read_weighted hw (coefficient_pos hs) (h.comp ((hl.lift.comp Run.fst).pair Run.snd))
    (fun i => (hu (L i)).1)
  · simpa only [cast_coefficient] using summable_payments hs hu
  · simpa only [cast_coefficient] using hx

end BoundaryDomains.Effective
