import Theoretical.Bounds.SharpLoss.ShortInformation
import Theoretical.Bounds.LinearSample.CombinedLoss

/-! # An explicit simultaneous loss before the Gibbs selection -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Real
open scoped Matrix Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] {w p : (A → Bool) → ℝ} {m k K Δ : ℕ}
variable {V E : Type} [Fintype E] {l r : E → V} {W : E → Weight A}

theorem expected_loss (hm : 0 < m) (hK : K = Fintype.card E) [Nonempty E]
    (hd : degreeLimit l r Δ) (hΔ : 0 < Δ) (q : E → Block ℝ k 1) (hq : ∀ e, energy (q e) = 1)
    {W : E → Weight (Grid m k K)} (hW : ∀ e x, 0 < W e x) (hn : ∀ x, ∑ e, W e x = 1) :
    (∑ e, m*moment (W e) (fun x => loss (sample (weightsAt l r W (l e)) x)
      (sample (weightsAt l r W (r e)) x) (q e))) ≤
        (∑ e, mass (W e))*(32*log Δ + 1472) := by
  have hk : 0 < K := hK.symm ▸ Fintype.card_pos
  have he (e : E) :
      m*moment (W e) (fun x => loss (sample (weightsAt l r W (l e)) x)
        (sample (weightsAt l r W (r e)) x) (q e)) ≤
        4*(4*excess (W e) (weightsAt l r W (l e))+4*excess (W e) (weightsAt l r W (r e))
        +(320*mass (W e)+32*(1/(K:ℝ))*excess (W e) (fun _ => 1))) := by
    refine (mul_le_mul_of_nonneg_left (moment_le (hW e) fun x =>
      loss_transfer (sample (weightsAt l r W (l e)) x) (sample (weightsAt l r W (r e)) x)
        (sample (W e) x) (hq e)) (Nat.cast_nonneg m)).trans ?_
    rw [moment_scale,moment_add,moment_add]
    linarith only [sample_four hm (hW e) (weights_positive hW l r (l e)),
      sample_four hm (hW e) (weights_positive hW l r (r e)),sample_bound hm hk (hq e) (hW e)]
  refine (sum_le_sum fun e _ => he e).trans ?_
  simp only [← Finset.mul_sum,sum_add_distrib,mass_sum hn]
  have hl := incident_budget (l:=l) (r:=r) (j:=l) hW hn (fun _ => Or.inl rfl) hd.1 hΔ
  have hr := incident_budget (l:=l) (r:=r) (j:=r) hW hn (fun _ => Or.inr rfl) hd.2 hΔ
  have ha := mul_le_mul_of_nonneg_left (uniform_budget hW hn)
    (show 0 ≤ 1/(K:ℝ) by positivity)
  rw [← hK,← mul_assoc,div_mul_cancel₀ _ (by positivity : (K:ℝ) ≠ 0),one_mul] at ha
  linarith only [hl,hr,ha]

end BoundaryDomains.Bounds.Local
