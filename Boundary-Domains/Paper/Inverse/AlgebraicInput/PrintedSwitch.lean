import Paper.Inverse.AlgebraicInput.RootProgram
import Paper.Inverse.EffectiveProgram.DegreeCompiler
import Paper.Inverse.OrderWindow.JointTheorem
import Statement.Inverse.AlgebraicInput.CertifiedDiagram

/-! # Dyadic strict witnesses for both switches of the printed lists -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Real Joint Clock Program CodeGraph
open scoped Classical

variable {A B : Data} {ha : Terminates (bracket A)} {hb : Terminates (bracket B)}
  {D : Diagram} {Q : ℕ} {u v K ρ : ℝ} {L : Curve} {α : ℚ}

theorem printed_dyadic (hx : Defines A u) (h : Terminates (bracket A)) :
    let P := program A h
    let k := orderFactor A h
    0 < k ∧ (∀ F, best F P.expr 0 = u) ∧
      ∀ᶠ n : ℕ in atTop, ∀ F, price F P.expr (k*2^n) 0 ≤ u+loss n := by
  obtain ⟨hk,he,hr⟩ := price_spec hx h
  refine ⟨hk,he,?_⟩
  filter_upwards [Joint.dyadic.eventually hr] with n hn F
  rw [loss_eq]
  exact hn F

theorem arithmetic_near (hx : Defines A u)
    (h : Compiled (program A ha).arithmetic.expr D.G Q K ρ) : NearStrict D.G := by
  obtain ⟨hk,hb,hc⟩ := printed_dyadic hx ha
  change Compiled (Program.arithmetic (program A ha).expr) D.G Q K ρ at h
  obtain ⟨hr,he,_⟩ := arithmetic_switch (program A ha).expr (hb _)
  refine strict_both h hk ?_ ?_
  · filter_upwards [hc] with n hn
    rw [hr,arithmetic_price (Or.inl rfl) _ (by positivity)]
    exact hn .rational
  exact Eventually.of_forall fun n => by
    rw [he,arithmetic_free,zero_add]
    exact (loss_pos n).le

theorem limiting_near (hx : Defines A u)
    (h : Compiled (program A ha).limiting.expr D.G Q K ρ) : NearStrict D.G := by
  obtain ⟨hk,hb,hc⟩ := printed_dyadic hx ha
  have he (F : Coeff) := (limit_switch_best (program A ha).expr F).trans (hb F)
  refine strict_both ((program A ha).limiting_compiled h) hk ?_ ?_
  · filter_upwards [hc] with n hn
    rw [he,limit_switch_price]
    exact hn .rational
  filter_upwards [hc] with n hn
  rw [he,limit_switch_price]
  exact hn .complex

theorem layer_near {D₁ D₂ D₃ : Diagram} {q₁ q₂ q₃ : ℕ}
    (ha : NearStrict D₁.G) (hb : NearStrict D₂.G) (hc : NearStrict D₃.G) (r : ℕ) :
    NearStrict (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G := by
  obtain ⟨_,_,_,⟨_,_,hf⟩,_⟩ := (D₁.triple D₂ D₃).cubic_spec r
  exact near_shift (near_sum (near_sum ha hb) hc) (triple_transfer hf)

end BoundaryDomains.Isolator
