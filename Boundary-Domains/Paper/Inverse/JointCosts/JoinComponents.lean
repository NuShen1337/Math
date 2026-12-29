import Paper.Inverse.JointCosts.TwoStrict
import Theoretical.Inverse.JointCosts.ProgramWindows
import Theoretical.Inverse.IntegerLevels.WindowInterpolation

/-! # Combining components at the same positive order -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem near_sum (h : NearStrict G) (g : NearStrict H) : NearStrict (G ⊕g H) := by
  obtain ⟨i,hi,hr⟩ := h
  obtain ⟨j,hj,hs⟩ := g
  refine ⟨i*j*2,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [ht.eventually hr,ht.eventually hs] with n h₁ h₂ F
  rw [strict_sum,show strict F G.Adj + strict F H.Adj - loss n =
    (strict F G.Adj-loss (n+1))+(strict F H.Adj-loss (n+1)) by linarith [loss_twice n],
    mul_assoc _ 2,← pow_succ']
  exact combine ((h₁ F).multiple (by positivity) (Nat.mul_dvd_mul_right (dvd_mul_right _ _) _))
    ((h₂ F).multiple (by positivity) (Nat.mul_dvd_mul_right (dvd_mul_left _ _) _))

theorem upper_sum (h : UpperWindow L G q) (g : UpperWindow L H k) :
    UpperWindow L (G ⊕g H) (q+k) := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨b,_,hf⟩ := g
  refine ⟨max c b,hc.trans_le (le_max_left _ _),?_⟩
  filter_upwards [he,hf] with z hx hy d hd ht
  have ht' := L.window_positive d
  rw [Nat.cast_add]
  rw [max_mul_of_nonneg _ _ ht'.le,max_le_iff] at ht
  exact combine (hx d hd ht.1) (hy d hd ht.2)

theorem component_sum (h : Component L G q u v) (g : Component L H k a b) :
    Component L (G ⊕g H) (q+k) (u+a) (v+b) := by
  refine ⟨?_,?_,?_,upper_sum h.upper g.upper,near_sum h.near g.near⟩
  · rw [strict_sum,h.rat,g.rat,Nat.cast_add]
    ring
  · rw [strict_sum,h.analytic,g.analytic,Nat.cast_add]
    ring
  filter_upwards [positive,h.cap,g.cap] with z hz ha hb
  rw [envelope_sum _ _ _ hz.le,Nat.cast_add]
  exact add_le_add ha hb

theorem lower_sum (h : Component L G q u v) (g : Component L H k a b)
    (hl : LowerWindow L H k) : LowerWindow L (G ⊕g H) (q+k) := by
  obtain ⟨c,hc,he⟩ := hl
  refine ⟨c,hc,?_⟩
  filter_upwards [h.cap,g.cap,he] with z ha hb hs D hD
  rw [Nat.cast_add] at hD
  exact hs D ((full_sum_iff ha hb).mp hD).2

end BoundaryDomains.Joint
