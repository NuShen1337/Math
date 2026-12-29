import Paper.Inverse.JointCosts.SwitchOrders
import Paper.Inverse.JointCosts.ClockOrders

/-! # Realizing the arithmetic and limiting gaps separately -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

open Factor

theorem arithmetic_graph (siegel : SiegelFourSquares) (L : Curve)
    (hu : 0 ≤ u) (ha : IsAlgebraic ℚ u) :
    ∃ (Y : Type) (_ : Fintype Y) (H : SimpleGraph Y) (q : ℕ), Component L H q u 0 := by
  obtain ⟨Y,I,i,f,k,hk,hb,hc⟩ := switch_input hu ha
  obtain ⟨Z,j,H,q,C,r,h⟩ := Compiler.program_realization siegel (arithmetic f)
  obtain ⟨hr,he,_⟩ := arithmetic_switch f (hb _)
  refine ⟨Z,j,H,q,⟨by linarith [h.strictValue .rational],by linarith [h.strictValue .complex],
    compiled_cap h,compiled_upper h one_pos (arithmetic_orders L f),strict_both h hk ?_ ?_⟩⟩
  · filter_upwards [hc] with n hn
    rw [hr,arithmetic_price (Or.inl rfl) f (by positivity)]
    exact hn.1
  exact Eventually.of_forall fun n => by
    rw [he,arithmetic_free,zero_add]
    exact (loss_pos n).le

theorem limiting_graph (siegel : SiegelFourSquares) (L : Curve)
    (hv : 0 ≤ v) (ha : IsAlgebraic ℚ v) :
    ∃ (Y : Type) (_ : Fintype Y) (H : SimpleGraph Y) (q : ℕ), Component L H q 0 v := by
  obtain ⟨Y,I,i,f,k,hk,hb,hc⟩ := switch_input hv ha
  obtain ⟨Z,j,H,q,C,r,h⟩ :=
    Compiler.program_realization siegel (limitGate f RootTable.unitProgram)
  have he (F : Coeff) := (limit_switch_best f F).trans (hb F)
  refine ⟨Z,j,H,q,⟨by linarith [h.strictValue .rational,he .rational],
    by linarith [h.strictValue .complex,he .complex],compiled_cap h,
    compiled_upper h one_pos (limiting_orders L f),strict_both h hk ?_ ?_⟩⟩
  · filter_upwards [hc] with n hn
    rw [he,limit_switch_price]
    exact hn.1
  filter_upwards [hc] with n hn
  rw [he,limit_switch_price]
  exact hn.2

end BoundaryDomains.Joint
