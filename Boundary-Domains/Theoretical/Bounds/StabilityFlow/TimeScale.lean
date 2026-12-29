import Statement.Bounds.FlowLimits.OrderAtTime

/-! # A positive window sufficient at the stated double-logarithmic observation time -/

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
variable {a c η : ℝ}

theorem probe_limit (ha : 0 < a) :
    Tendsto (probeWindow a) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Tendsto (fun η : ℝ => Real.log (1/η)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have he : Tendsto (fun η : ℝ => Real.exp (2*Real.log (Real.log (1/η))/a))
      (𝓝[>] 0) atTop := by
    apply Real.tendsto_exp_atTop.comp
    exact ((Real.tendsto_log_atTop.comp h).const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_div_const ha
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop he,
    Eventually.of_forall fun η => show 0 < probeWindow a η by unfold probeWindow; positivity⟩

theorem probe_large (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, Real.log (1/η) < c * (1 / probeWindow a η)^a := by
  have h : Tendsto (fun η : ℝ => Real.log (1/η)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [h.eventually (eventually_gt_atTop ((2:ℝ)^a/c))] with η hη
  let L := Real.log (1/η)
  have hl : 0 < L := lt_trans (by positivity) hη
  have he : (1 / probeWindow a η)^a = L^2 / (2:ℝ)^a := by
    change (1/(2 / Real.exp (2*Real.log L/a)))^a = _
    rw [one_div,inv_div,Real.div_rpow (by positivity) (by norm_num),
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,div_mul_cancel₀ _ ha.ne',
      two_mul,Real.exp_add,Real.exp_log hl,sq]
  rw [he,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  have hx : (2:ℝ)^a < L*c := (div_lt_iff₀ hc).mp hη
  exact (mul_lt_mul_of_pos_left hx hl).trans_eq (by ring)

theorem probe_remainder (ha : 0 < a) (hη : 0 < η) (ht : 0 < T)
    (hw : probeWindow a η ≤ 1) (hd : delay a η ≤ T) :
    Real.log (1+1/probeWindow a η) / T ≤ η := by
  let L := 2*Real.log (Real.log (1/η))/a
  have he : 2 ≤ Real.exp L := by
    have hh : 2 / Real.exp L ≤ 1 := hw
    simpa using (div_le_iff₀ (Real.exp_pos L)).mp hh
  have hh : 1 + 1/probeWindow a η ≤ Real.exp L := by
    change 1 + 1/(2 / Real.exp L) ≤ Real.exp L
    rw [one_div,inv_div]
    linarith
  rw [div_le_iff₀ ht]
  refine (Real.log_le_log (by unfold probeWindow;positivity) hh).trans ?_
  rw [Real.log_exp,show L = delay a η * η by unfold L delay; field_simp]
  rw [mul_comm η]
  exact mul_le_mul_of_nonneg_right hd hη.le

end BoundaryDomains.Bounds.Flow
