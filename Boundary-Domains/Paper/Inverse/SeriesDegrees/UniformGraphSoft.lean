import Paper.Foundations.RealInput.RealOrder
import Paper.Inverse.SeriesDegrees.UniformGraphStrict
import Paper.Foundations.EffectiveCuts.SoftTest

/-! # Recovering all right limits from one right limit above the jump -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

open FiniteTest

theorem series_soft (hr : RealInput.Ordinary) (hl : Run Zero L)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) (ht : Run Zero T)
    (hs : OneSeries U.G m ρ T L) (hx : Run X jump) :
    Reads X U.a ↔ Measures X Graph.a := by
  have eq : U.a = onSeries m ρ T L Graph.a := hs.exactValue.limiting
  constructor
  · intro h
    rw [eq] at h
    exact from_right ht hl hc hs soft_range ((soft_upper (RealInput.finite_order hr)).swap hx) h
  · intro h
    exact h.at_input U

end BoundaryDomains.Effective
