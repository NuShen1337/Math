import Paper.Inverse.JointCosts.UniformStrict
import Paper.Inverse.ClockWindow.ClockProfile
import Paper.Inverse.FixedOrder.ClockInterpolation
import Paper.Inverse.Neutral.NeutralProgram
import Theoretical.Inverse.JointCosts.ProgramWindows

/-! # The neutral component and a strict witness of order 704 times a power of two -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem clock_zero (L : Curve) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d → L.allowance*L.window d ≤ t →
      price .complex (neutral L.p L.q) d t = 0 := by
  filter_upwards [positive] with t ht d hd he
  obtain ⟨_,X,hX,_,hx⟩ := L.clock_interpolation d
  exact (no_charge _ ht.le hd).mpr ⟨X,hX,fun j => (hx j).trans he⟩

theorem clock_component (h : Compiled (neutral L.p L.q) G q K ρ) :
    Component L G q 0 0 ∧ LowerWindow L G q ∧
      ∀ n : ℕ, Reaches .rational G.Adj 0 ((q:ℝ) - loss n) (704*2^n) := by
  obtain ⟨a⟩ := trajectory L.hq L.hp.le
  have hv (F : Coeff) : strict F G.Adj = q := by
    linarith [h.strictValue F,(neutral_endpoints F L.hq L.hp.le).1]
  have hh (F : Coeff) (n : ℕ) : price F (neutral L.p L.q) (8*2^n) 0 ≤
      best F (neutral L.p L.q) 0 + loss n := by
    rw [(neutral_endpoints F L.hq L.hp.le).1,zero_add]
    exact (a.cost L.hq L.hp.le F n).1
  obtain ⟨c,hc,hl⟩ := clock_window_lower L
  refine ⟨⟨by simp [hv],by simp [hv],compiled_cap h,
    compiled_upper h (L.clock_interpolation 1).1 (clock_zero L),
    strict_both h (by decide : 0 < 8) (.of_forall (hh _)) (.of_forall (hh _))⟩,
    compiled_lower h hc hl,?_⟩
  intro n
  have he := strict_target h (by positivity) (hh .rational n)
  rw [hv,Factor.multiplier,show 11*(8*2^n*8) = 704*2^n by ring] at he
  exact he

end BoundaryDomains.Joint
