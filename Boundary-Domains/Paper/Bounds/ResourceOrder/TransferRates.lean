import Theoretical.Bounds.ResourceOrder.GrowthTransfer
import Paper.Bounds.ResourceOrder.ShiftedScale

/-! # The two logarithmic exponent comparisons -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

open Real Filter Topology

variable {X Y : Type*} (A : Experiment X) (B : Experiment Y)
  {a b α t K L c : ℝ}

theorem squared_rates (hi : ∀ y, ∃ d : ℕ, B.cost y = d)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < α) (hK : 0 < K) (hL : 0 < L)
    (hy : ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ D : ℝ, 0 < D ∧ B.actual w (t+c) = D ∧
      a*w^(-α) ≤ log D ∧ log D ≤ b*w^(-α))
    (move : ∀ z x, 0 < z → A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.error y ≤ K*z ∧ t+c ≤ B.score y ∧ B.cost y ≤ 11*A.cost x)
    (read : ∀ w s y, 0 ≤ w → B.error y ≤ w → s ≤ B.score y →
      ∃ x, A.error x ≤ L*Real.sqrt w ∧ s-c ≤ A.score x ∧ A.cost x ≤ B.cost y) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ D : ℝ, 0 < D ∧ A.actual z t = D ∧ l*z^(-α) ≤ log D ∧
        log D ≤ u*z^(-(2*α)) := by
  have h := A.log_exponents B ha hb hp hK hL (n:=2) (by decide) hy
    (fun z hz => by
      simpa using A.square_scale B hi hz.le hL (K:=K) (t:=t)
        (c:=c) (fun x => move z x hz) read)
  simpa using h

theorem linear_rates (hi : ∀ y, ∃ d : ℕ, B.cost y = d)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < α) (hK : 0 < K) (hL : 0 < L)
    (hy : ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ D : ℝ, 0 < D ∧ B.actual w (t+c) = D ∧
      a*w^(-α) ≤ log D ∧ log D ≤ b*w^(-α))
    (move : ∀ z x, 0 < z → A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.error y ≤ K*z ∧ t+c ≤ B.score y ∧ B.cost y ≤ 11*A.cost x)
    (read : ∀ w s y, 0 ≤ w → B.error y ≤ w → s ≤ B.score y →
      ∃ x, A.error x ≤ L*w ∧ s-c ≤ A.score x ∧ A.cost x ≤ B.cost y) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ D : ℝ, 0 < D ∧ A.actual z t = D ∧ l*z^(-α) ≤ log D ∧
        log D ≤ u*z^(-α) := by
  have h := A.log_exponents B ha hb hp hK hL (n:=1) (by decide) hy
    (fun z hz => by
      simpa using A.linear_scale B hi hz.le hL (K:=K) (t:=t)
        (c:=c) (fun x => move z x hz) read)
  simpa using h

end BoundaryDomains.Bounds.Experiment
