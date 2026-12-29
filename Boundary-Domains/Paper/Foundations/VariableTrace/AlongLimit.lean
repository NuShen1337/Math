import Paper.Foundations.VariableTrace.AlongCriterion

/-! # The ultralimit trace on every representative -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Topology Matrix Program
open Tracial (mean mean_bound mean_sub mean_norm)
open scoped Matrix Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {ω : Filter ℕ}

theorem negligible.mean_limit {A : Family m} (ha : negligible ω A) :
    Tendsto (fun i => mean (A.val i)) ω (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  unfold negligible at ha
  have hu := ha.sqrt
  rw [Real.sqrt_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => norm_nonneg _) fun i => Real.le_sqrt_of_sq_le (mean_bound _)

theorem mean_converges (w : Ultrafilter ℕ) (A : Family m) :
    Tendsto (fun i => mean (A.val i)) (w : Filter ℕ)
      (𝓝 (limUnder (w : Filter ℕ) (fun i => mean (A.val i)))) := by
  apply tendsto_nhds_limUnder
  obtain ⟨c,hc⟩ := A.property
  let f (i : ℕ) := mean (A.val i)
  have hb : Metric.closedBall (0:ℂ) c ∈ Ultrafilter.map f w := by
    apply Ultrafilter.mem_map.mpr
    apply Filter.mem_of_superset Filter.univ_mem
    intro i _
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (mean_norm _).trans (hc i))
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) c).ultrafilter_le_nhds' _ hb
  exact ⟨z,by rwa [Ultrafilter.coe_map] at hz⟩

theorem tau_limit (w : Ultrafilter ℕ) (A : Family m) :
    Tendsto (fun i => mean (A.val i)) (w : Filter ℕ) (𝓝 (tau m w (quotient w A))) := by
  let X := quotient (w : Filter ℕ) A
  have h := ((quotient_eq A (Quotient.out X)).mp (quotient_out X).symm).mean_limit
  have h₁ : Tendsto (fun i => mean (A.val i) - mean ((Quotient.out X).val i))
      (w : Filter ℕ) (𝓝 0) := by
    simp_rw [← mean_sub]
    exact h
  have h₂ := h₁.add (mean_converges w (Quotient.out X))
  simp only [sub_add_cancel,zero_add] at h₂
  exact h₂

theorem tau_add (w : Ultrafilter ℕ) (X Y : Product m w) :
    tau m w (X+Y) = tau m w X + tau m w Y := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  obtain ⟨B,rfl⟩ := quotient_onto _ _ Y
  rw [← map_add]
  apply tendsto_nhds_unique (tau_limit _ _)
  exact ((tau_limit w A).add (tau_limit w B)).congr fun i =>
    (show mean (A.val i) + mean (B.val i) = mean (A.val i + B.val i) by
      rw [mean,mean,mean,trace_add,add_div])

theorem tau_cyclic (w : Ultrafilter ℕ) (X Y : Product m w) :
    tau m w (X*Y) = tau m w (Y*X) := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  obtain ⟨B,rfl⟩ := quotient_onto _ _ Y
  rw [← map_mul,← map_mul]
  apply tendsto_nhds_unique (tau_limit _ _)
  exact (tau_limit w (B*A)).congr fun i =>
    (show mean (B.val i * A.val i) = mean (A.val i * B.val i) by rw [mean,mean,trace_mul_comm])

theorem tau_linear (w : Ultrafilter ℕ) (z : ℂ) (X : Product m w) :
    tau m w (z • X) = z * tau m w X := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  rw [← map_smul]
  apply tendsto_nhds_unique (tau_limit _ _)
  exact ((tau_limit w A).const_mul z).congr fun i =>
    (show z * mean (A.val i) = mean (z • (A.val i)) by
      rw [mean,mean,trace_smul,smul_eq_mul,mul_div_assoc])

theorem tau_adjoint (w : Ultrafilter ℕ) (X : Product m w) :
    tau m w (star X) = star (tau m w X) := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  rw [quotient_star]
  apply tendsto_nhds_unique (tau_limit _ _)
  exact (tau_limit w A).star.congr fun i =>
    (show star (mean (A.val i)) = mean ((A.val i)ᴴ) by
      rw [mean,mean,trace_conjTranspose,star_div₀,star_natCast])

end BoundaryDomains.Along
