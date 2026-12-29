import Statement.Inverse.Realization.JointData

/-! # Positive tolerances, bounded rescalings and cofinal dyadic orders -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem small (ht : 0 < t) : ∀ᶠ z : ℝ in 𝓝[>] 0, z ≤ t :=
  eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds ht)

theorem positive : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z :=
  self_mem_nhdsWithin

theorem scale_window (hK : 0 < K) :
    Tendsto (fun z : ℝ => K*z) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,positive.mono fun z hz => mul_pos hK hz⟩
  have h : Continuous (fun x : ℝ => K*x) := continuous_const.mul continuous_id
  simpa using (h.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)).tendsto

theorem divide_window (hK : 0 < K) :
    Tendsto (fun z : ℝ => z/K) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa only [div_eq_inv_mul] using scale_window (inv_pos.mpr hK)

theorem loss_pos (n : ℕ) : 0 < loss n := by
  unfold loss
  positivity

theorem loss_twice (n : ℕ) : loss (n+1)+loss (n+1) = loss n := by
  unfold loss
  rw [pow_succ]
  ring

theorem loss_eq (n : ℕ) : loss n = 1/((2^n:ℕ):ℝ) := by
  simp [loss]

theorem dyadic : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

end BoundaryDomains.Joint
