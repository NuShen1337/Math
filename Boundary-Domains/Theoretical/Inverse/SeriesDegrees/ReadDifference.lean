import Theoretical.Inverse.SeriesDegrees.ReadLeft
import Theoretical.Inverse.SeriesDegrees.ReadTotal

/-! # Turning upper comparisons into lower comparisons by subtracting from graph size -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem lower_unused {u : Graph → ℝ}
    (h : Lists X (fun p : Graph × ℚ => u p.1 < (p.2:ℝ))) :
    Lists X (fun p : Graph × ℚ => (p.2:ℝ) < unused u p.1) := by
  apply (h.comp (Run.fst.pair (Run.fst.order.toRat.qsub Run.snd))).ext
  intro p
  rw [Rat.cast_sub,Rat.cast_natCast,unused,graphSize]
  constructor <;> intro h <;> linarith

theorem from_right {u : Graph → ℝ} (ht : Run Zero T) (hl : Run Zero L)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) (hs : OneSeries U.G m ρ T L)
    (hu : ∀ G, 0 ≤ u G ∧ u G ≤ G.n)
    (h : Lists X (fun p : Graph × ℚ => u p.1 < (p.2:ℝ)))
    (hx : Reads X (onSeries m ρ T L u)) : Measures X u := by
  have he := series_unused ht hl hs hu hx
  have hm := from_left ht hl hc hs (unused_bounds hu) (lower_unused h) he
  have hv : Measures X graphSize := by
    apply (Run.id.order.toRat.measure).ext
    intro G
    exact Rat.cast_natCast _
  exact (hv.sub hm).ext (fun G => by rw [unused,sub_sub_cancel])

end BoundaryDomains.Effective
