import Statement.Foundations.Busy.BusyFamilyData
import Theoretical.Foundations.BusyScales.ScaleOrders
import Theoretical.Foundations.Busy.TimeBound

/-! # Why inversion still gives eventual domination -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem below_busy {D u : ℕ → ℕ} {n₀ : ℕ} (hu : Run Zero u)
    (hl : ∀ n ≥ n₀, BB (inverseScale u n) < D n) : Dominates D := by
  intro f hf
  obtain ⟨k,hk⟩ := BB_dominates (size_scan hf hu)
  refine ⟨max n₀ (paddingScale u k),fun n hn => ?_⟩
  have hkn := inverse_at (le_of_max_le_right hn)
  have hs := Finset.le_sup (f:=f) (Finset.mem_range.mpr (inverse_next u n))
  exact hs.trans_lt ((hk _ hkn).trans (hl n (le_of_max_le_left hn)))

theorem dominated_larger {f g : ℕ → ℕ} (h : Dominates f) (hg : ∀ i, f i ≤ g i) :
    Dominates g := by
  intro u hu
  obtain ⟨n,hn⟩ := h u hu
  exact ⟨n,fun i hi => (hn i hi).trans_le (hg i)⟩

end BoundaryDomains.Effective
