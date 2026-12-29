import Theoretical.Inverse.Timetable.TimesCover
import Theoretical.Inverse.Processor.StepBus
import Theoretical.Inverse.Counter.RealEntry

/-! # From a test inequality on fixed witnesses to the rank of a payment -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable [Algebra ℂ R] {f : ℕ → Op V} {g : Core → R} {Z' : ℕ → Bus V → R}

theorem Costs.idle (h : Costs D f x Z') (he : (f t).ends=false) :
    D.rk (Z' t none) ≤ growth t*x := by
  have hu := h t (.inr (.inr (.inr true)))
  rw [eval_reward,Op.give] at hu
  simpa only [he,Bool.false_eq_true,↓reduceIte,value_zero,sub_zero] using hu

theorem Costs.payment (h : Costs D f x Z') (hx : 0 ≤ x)
    (hc : Payment.Closed D S) (hr : Repairs D S) (hi : ∀ t i, Z' t i ∈ S)
    (hk : Tallies f k) (hh : Segment f n l)
    (hs : ∀ g, Valid S g → ∀ y, 0 ≤ y → (∀ j ≤ l, D.rk (computed f n g j) ≤ y) →
      D.rk (earned f n g l) ≤ a+64^(n+l+1)*y) :
    D.rk (Z' (n+l) none) ≤ a+(64^(n+l+1)+1)*((k:ℝ)^(n+l+2)*x) := by
  obtain ⟨g,hg,he⟩ := h.initial hc hr (hi n) hh.starts
  have hc' := hs g hg _ (by positivity : 0 ≤ (k:ℝ)^(n+l+2)*x)
    (fun _ ht => h.single_test hx hk hh he ht)
  have hp := keep_left (h.earn hx hk hh he).symm hc'
  exact hp.trans_eq (by ring)

end BoundaryDomains.Controller
