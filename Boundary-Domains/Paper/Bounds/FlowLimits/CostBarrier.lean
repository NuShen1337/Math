import Theoretical.Bounds.StabilityFlow.TimeScale

/-! # Small orders cannot reach the integer cap at the probe window -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open Filter Topology
variable {q : ℕ} {a c : ℝ}

theorem delay_positive (ha : 0 < a) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < delay a η := by
  have h : Tendsto (fun η : ℝ => Real.log (1/η)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [self_mem_nhdsWithin,h.eventually (eventually_gt_atTop 1)] with η hη hh
  have hη' : 0 < η := hη
  have hl := Real.log_pos hh
  unfold delay
  exact div_pos (mul_pos (by norm_num) hl) (mul_pos ha hη')

theorem probe_obstruction (ha : 0 < a) (hc : 0 < c)
    (h : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ m, Reaches .complex E z q m →
      c * (1/z)^a ≤ Real.log m) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ m, Reaches .complex E (probeWindow a η) q m →
      1/η < (m:ℝ) := by
  filter_upwards [(probe_limit ha).eventually h,probe_large ha hc,self_mem_nhdsWithin]
    with η hh hl hη
  intro m hm
  have hg := hl.trans_le (hh m hm)
  have he : 0 < η := hη
  have hm' : 0 < m := hm.1
  exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hg

end BoundaryDomains.Bounds.Flow
