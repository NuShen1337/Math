import Statement.Bounds.LayerPrice.ChargeData

/-! # The two errors vanish as the observation time grows -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

theorem affine_limit (a K : ℝ) :
    Tendsto (fun T : ℝ => a-K/Real.sqrt T) atTop (𝓝 a) := by
  simpa using (tendsto_const_nhds (x:=a)).sub
    ((tendsto_const_nhds (x:=K)).div_atTop Real.tendsto_sqrt_atTop)

theorem delta_limit (V : Type) [Fintype V] [Nonempty V] :
    Tendsto (delta V) atTop (𝓝 0) := by
  let c := 5*(Fintype.card V:ℝ)^2
  have hc : 0 < c := by unfold c; positivity
  have h₁ : Tendsto (fun t : ℝ => 1+c*t) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun t => c*t)
    · exact fun _ => le_add_of_nonneg_left zero_le_one
    exact tendsto_id.const_mul_atTop hc
  have h₂ : Tendsto (fun t : ℝ => Real.log (1+c*t)/(1+c*t)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h₁
  have h₃ : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₄ := h₃.add (h₂.mul (h₃.add (tendsto_const_nhds (x:=c))))
  rw [zero_mul,add_zero] at h₄
  apply h₄.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change 1/t+Real.log (1+c*t)/(1+c*t)*(1/t+c) = (1+Real.log (1+c*t))/t
  field_simp

end BoundaryDomains.Bounds.Budget
