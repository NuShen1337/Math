import Paper.Foundations.Busy.WindowWitness
import Theoretical.Foundations.Busy.BusyInstances

/-! # Monotonicity from the exact order to the approximate order -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {F : Samples}

theorem Separated.near_le_hit (h : Separated F) (n : ℕ) :
    F.D .near n ≤ F.D .hit n := by
  refine maximum_bound (le_max_left _ _) ?_
  intro e he hn
  have hhit := h.first .hit e n
  have hnear := strict_to_near hhit
  have hmin : firstOrder .near (F.pad e n) ≤ firstOrder .hit (F.pad e n) :=
    Nat.sInf_le (s:={d | succeeds .near (F.pad e n) d}) hnear
  exact hmin.trans (first_le_maximum (generated F he hn))

end BoundaryDomains.Effective
