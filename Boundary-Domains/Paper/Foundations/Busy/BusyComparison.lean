import Paper.Foundations.Busy.LowerCycle
import Paper.Foundations.Busy.UpperCycle
import Paper.Foundations.Busy.NearHit
import Theoretical.Foundations.BusyScales.TimeDomination

/-! # The two-sided dimension comparison and eventual domination -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {F : Samples}

theorem busy_comparison (h : Separated F) (q : Computes Zero query) :
    ∃ ρ σ : ℕ → ℕ, GrowthScale ρ ∧ GrowthScale σ ∧
      ∃ n₀, ∀ n ≥ n₀, BB (ρ n) < F.D .near n ∧
        F.D .near n ≤ F.D .hit n ∧ F.D .hit n ≤ BB (σ n) := by
  obtain ⟨u,hu,n₀,hl⟩ := h.lower_change q
  obtain ⟨v,hv,hr⟩ := h.upper_change q
  exact ⟨_,_,inverse_growth hu,padding_growth hv,n₀,
    fun n hn => ⟨hl n hn,h.near_le_hit n,hr n⟩⟩

theorem busy_growth (h : Separated F) (q : Computes Zero query) (b : Aim) :
    Dominates (F.D b) := by
  obtain ⟨u,hu,n₀,hl⟩ := h.lower_change q
  have hn := below_busy hu hl
  cases b
  · exact hn
  · exact dominated_larger hn h.near_le_hit

end BoundaryDomains.Effective
