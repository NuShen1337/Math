import Paper.Inverse.TraceAlgebra.TraceProduct

/-! # The normalized trace of a class is the ultralimit for every lift -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Ultrafilter ℕ}

variable {d : ℕ}

theorem mean_converges (ω : Ultrafilter ℕ) (A : SeqMat) :
    Tendsto (fun n => mean (A.val n)) (ω : Filter ℕ)
      (𝓝 (limUnder (ω : Filter ℕ) (fun n => mean (A.val n)))) := by
  apply tendsto_nhds_limUnder
  obtain ⟨c,hc⟩ := bounded_norm A
  let f (n : ℕ) := mean (A.val n)
  have hb : Metric.closedBall (0:ℂ) c ∈ Ultrafilter.map f ω := by
    apply Ultrafilter.mem_map.mpr
    apply Filter.mem_of_superset Filter.univ_mem
    intro n _
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (mean_norm _).trans (hc n))
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) c).ultrafilter_le_nhds' _ hb
  exact ⟨z,by rwa [Ultrafilter.coe_map] at hz⟩

theorem tau_limit (ω : Ultrafilter ℕ) (A : SeqMat) :
    Tendsto (fun n => mean (A.val n)) (ω : Filter ℕ)
      (𝓝 (tau ω (quotient (ω : Filter ℕ) A))) := by
  let X := quotient (ω : Filter ℕ) A
  have h := ((quotient_eq A (Quotient.out X)).mp (quotient_out X).symm).mean_limit
  have h₁ : Tendsto (fun n => mean (A.val n) - mean ((Quotient.out X).val n))
      (ω : Filter ℕ) (𝓝 0) := by
    simp_rw [← mean_sub]
    exact h
  have h₂ := h₁.add (mean_converges ω (Quotient.out X))
  simp only [sub_add_cancel,zero_add] at h₂
  exact h₂

theorem tau_add (ω : Ultrafilter ℕ) (X Y : Product (ω : Filter ℕ)) :
    tau ω (X+Y) = tau ω X + tau ω Y := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  obtain ⟨B,rfl⟩ := quotient_onto _ Y
  rw [← map_add]
  apply tendsto_nhds_unique (tau_limit _ _)
  exact ((tau_limit ω A).add (tau_limit ω B)).congr (fun n =>
    (show mean (A.val n) + mean (B.val n) = mean (A.val n + B.val n) by
      rw [mean,mean,mean,trace_add,add_div]))

theorem tau_cyclic (ω : Ultrafilter ℕ) (X Y : Product (ω : Filter ℕ)) :
    tau ω (X*Y) = tau ω (Y*X) := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  obtain ⟨B,rfl⟩ := quotient_onto _ Y
  rw [← map_mul,← map_mul]
  apply tendsto_nhds_unique (tau_limit _ _)
  exact (tau_limit ω (B*A)).congr (fun n =>
    (show mean (B.val n * A.val n) = mean (A.val n * B.val n) by rw [mean,mean,trace_mul_comm]))

theorem scalar_limit (hω : (ω : Filter ℕ) ≤ atTop) (z : ℂ) :
    tau ω (algebraMap ℂ _ z) = z := by
  rw [← (quotient (ω : Filter ℕ)).commutes]
  apply tendsto_nhds_unique (tau_limit _ _)
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono hω] with n hn
  rw [Algebra.algebraMap_eq_smul_one]
  change z = mean (z • (1 : Square n))
  rw [mean,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

end BoundaryDomains.Tracial
