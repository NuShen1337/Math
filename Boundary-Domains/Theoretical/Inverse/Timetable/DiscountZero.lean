import Statement.Inverse.Timetable.PricingData
import Theoretical.Inverse.Timetable.TimesCover
import Theoretical.Inverse.Discount.DiscountSum

/-! # Deleting the silent clock ticks from a convergent series -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable {u : ℕ → ℝ} {T : ℕ → ℕ}

theorem UnitStream.payouts (hu : UnitStream u) (h : StrictMono T) (hs : 0 < s) (hs' : s<1) :
    HasSum (payout s T u) (series s (stream T u)) := by
  have hc : ∀ t ∉ Set.range T, weightAt s t * stream T u t = 0 := by
    intro t ht
    have hx : t ≠ T (epoch T t) := fun e => ht ⟨_,e.symm⟩
    simp [stream,hx]
  have ha := (h.injective.hasSum_iff hc).mpr ((hu.sparse T).sums hs hs')
  simp only [Function.comp_def,stream_tick h] at ha
  exact ha

theorem UnitStream.payout_sum (hu : UnitStream u) (h : StrictMono T) (hs : 0 < s) (hs' : s<1) :
    HasSum (payout s T u) (proceeds s T u) :=
  (hu.payouts h hs hs').summable.hasSum

theorem UnitStream.tariff_eq (hu : UnitStream u) (h : StrictMono T) (hs : 0 < s) (hs' : s<1) :
    tariff s T u=2+debit s (stream T u) := by
  unfold tariff proceeds
  rw [(hu.payouts h hs hs').tsum_eq,(hu.sparse T).debit_eq hs hs',add_sub_assoc]

end BoundaryDomains.Controller
