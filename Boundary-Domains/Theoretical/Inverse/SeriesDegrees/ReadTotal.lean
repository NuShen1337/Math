import Theoretical.Inverse.SeriesDegrees.ComputeVolume

/-! # Removing the known rational part and complementing the readings -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem Reads.difference {x y : ℝ} (hx : Reads X x) (hy : Reads X y) : Reads X (x-y) := by
  exact Measures.sub hx hy

theorem series_total {u : Graph → ℝ} (h : Reads X (onSeries m ρ T L u)) :
    Reads X (∑' i, paymentWeight ρ T L i * u (L i)) := by
  have hc : Reads X (fixedPart m ρ:ℝ) := Measures.const _
  have he := h.difference hc
  unfold onSeries at he
  rw [cast_fixedPart,add_sub_cancel_left] at he
  exact he

theorem series_unused {u : Graph → ℝ} (ht : Run Zero T) (hl : Run Zero L)
    (hs : OneSeries U.G m ρ T L) (hu : ∀ G, 0 ≤ u G ∧ u G ≤ G.n)
    (h : Reads X (onSeries m ρ T L u)) :
    Reads X (∑' i, paymentWeight ρ T L i * unused u (L i)) := by
  have hi := summable_payments hs size_bounds
  have hj := summable_payments hs hu
  have hm : Reads X (∑' i, paymentWeight ρ T L i * graphSize (L i)) :=
    Measures.lift (total_mass ht hl hs)
  have he := hm.difference (series_total h)
  rw [← hi.tsum_sub hj] at he
  simpa only [unused,mul_sub] using he

end BoundaryDomains.Effective
