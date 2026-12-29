import Theoretical.Inverse.SoftReward.FractionCap
import Theoretical.Inverse.SoftReward.ErrorSlices
import Theoretical.Inverse.Payment.ChargeShift

/-! # Adding all quadratic charges and all missing measurement ranks -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

variable {D : Scale (Square d)}

theorem pair_losses (ht : D.tr = matrixTr d) (hp : IsStarProjection P)
    {f g : Fin n → Square d} (hg : Partial G P g) (h₁ : ∀ i, f i*g i=g i)
    (h₂ : ∀ i, g i*f i=g i) (C : Fin n × Fin n → Square d) (t : ℝ) :
    ∑ a ∈ G.cross, D.tr (g a.1 * g a.2) ≤ G.cross.card * t^2 * D.tr P +
      ∑ a ∈ G.cross, D.rk (errorPair t P (C a) (f a.1 * f a.2)) := by
  rw [mul_assoc (G.cross.card:ℝ),← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun a _ => overlap_charge ht hp (hg.proj _) (hg.proj _)
    (hg.inside _) ?_ _ _
  rw [← mul_assoc,h₂,mul_assoc,h₁]

theorem Game.soft_rejected (hs : G.sound D) (ht : D.tr = matrixTr d)
    (hp : IsStarProjection P) {f : Fin n → Square d} (h : Cells P f)
    (C : Fin n × Fin n → Square d) : D.tr P ≤ 4*G.softCost D (tau n) P f C := by
  obtain ⟨g,_,hg,he,h₁,h₂,ha,hw⟩ := (closed_all D).trim h (fun _ => Subring.mem_top _) G.inner
  have hv := hs P g hp ⟨hg,he,ha⟩
  have hx := pair_losses ht hp (show Partial G P g from ⟨hg,he,ha⟩) h₁ h₂ C (tau n)
  rw [add_assoc] at hw
  have hy := G.hole_charge D hp f g _ hw
  have hz := mul_le_mul_of_nonneg_right G.size_error (D.pos _ hp)
  unfold Game.loss at hv
  unfold Game.softCost Game.localCost
  linarith [D.pos _ hp]

end BoundaryDomains.Payment
