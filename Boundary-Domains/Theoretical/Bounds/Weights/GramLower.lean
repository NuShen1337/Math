import Theoretical.Bounds.Weights.Ports

/-! # Reading the lower certificate from block Gram tests -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {m k r : ℕ} {ε η : ℝ}

theorem entry_le (A : Block K m r) (i : Fin m) (j : Fin r) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace K (Fin r) := EuclideanSpace.single j 1
  have h := (PiLp.norm_apply_le _ i).trans (l2_opNorm_mulVec A v)
  change ‖(A *ᵥ v.ofLp) i‖ ≤ ‖A‖ * ‖v‖ at h
  simpa [v,mulVec_single] using h

theorem trace_le (A : Block K r r) : pair 1 A ≤ (r:ℝ)*‖A‖ := by
  rw [pair,conjTranspose_one,Matrix.one_mul,trace,map_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (RCLike.re_le_norm _).trans (entry_le A i i))

variable {X Y : Block K m r}

theorem frame_projection (hx : Xᴴ * X = 1) :
    IsProjection (X * Xᴴ) ∧ (X * Xᴴ).rank = r := by
  have hp : IsProjection (X * Xᴴ) := ⟨by simp,
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ,hx,Matrix.one_mul]⟩
  have tr := hp.trace_eq_rank
  rw [trace_mul_comm,hx,trace_one,Fintype.card_fin] at tr
  exact ⟨hp,by exact_mod_cast tr.symm⟩

theorem frame_overlap (hx : Xᴴ * X = 1) (Y : Block K m r) :
    pair (X * Xᴴ) (Y * Yᴴ) = energy (Xᴴ * Y) := by
  rw [pair,(frame_projection hx).1.hermitian,← Matrix.mul_assoc,trace_mul_comm,
    energy,pair,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem gram_error (hx : Xᴴ * X = 1) (hy : Yᴴ * Y = 1) (he : ‖Xᴴ * Y - 1‖ ≤ ε) :
    energy (X * Xᴴ - Y * Yᴴ) ≤ (r:ℝ) * (4*ε) := by
  obtain ⟨hp,hr⟩ := frame_projection hx
  obtain ⟨hq,hs⟩ := frame_projection hy
  rw [energy_diff,projection_energy hp,projection_energy hq,hr,hs,frame_overlap hx]
  have hi : energy (1 : Block K r r) = r := by simp [energy,pair]
  have h := energy_nonneg ((1 : Block K r r) - Xᴴ * Y)
  rw [energy_diff,hi] at h
  have ht := (trace_le ((1 : Block K r r) - Xᴴ * Y)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_rev ..).le.trans he) (Nat.cast_nonneg _))
  rw [pair_sub,← energy,hi] at ht
  linarith

variable {ι : Type*} {C : ℝ}

theorem Poincare.matrix {S : Finset ι} {T : Finset (ι × ι)} (h : Poincare S T C)
    (A : ι → Block K m m) :
    ∑ i ∈ S, energy (A i - center S A) ≤ C * ∑ e ∈ T, energy (A e.1 - A e.2) := by
  have he (a b : Fin m) :
      ∑ i ∈ S, ‖(A i - center S A) a b‖^2 ≤
        C * ∑ e ∈ T, ‖(A e.1 - A e.2) a b‖^2 := by
    have hr := h (fun i => RCLike.re (A i a b))
    have hi := h (fun i => RCLike.im (A i a b))
    simp only [RCLike.norm_sq_eq_def,Matrix.sub_apply,center,Matrix.smul_apply,Matrix.sum_apply,
      map_sub,RCLike.real_smul_eq_coe_mul,RCLike.re_ofReal_mul,RCLike.im_ofReal_mul,
      map_sum,Finset.sum_add_distrib,mul_add,← sq]
    exact add_le_add hr hi
  simp only [energy_entries]
  rw [Finset.sum_comm,Finset.sum_comm (s := T),Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (s := T),Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => he a b

variable {D κ : ℝ} {T : Fin k → Finset (Fin k × Fin k)}

theorem ClusterTests.lower (ht : ClusterTests T C D) (P : Fin k → Fin k → Block K m m)
    (hr : 0 < r) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hp : ∀ i j, i ≠ j → IsProjection (P i j) ∧ (P i j).rank = r)
    (hin : ∀ i e, e ∈ T i → energy (P i e.1 - P i e.2) ≤ (r:ℝ)*κ)
    (hout : ∀ i j, i ≠ j → pair (P i j) (P j i) ≤ (r:ℝ)*η) :
    (k:ℝ)*r / (1 + (k-1:ℝ) * (6*(C*D*κ) + 3*η)) ≤ m := by
  have hc := ht.constant
  have hd := ht.degree
  apply port_bound P (fun i => center (partners i) (P i)) ht.size hr (by positivity) hη hp _ hout
  intro i
  have h : ∑ e ∈ T i, energy (P i e.1 - P i e.2) ≤ ((T i).card:ℝ) * (r*κ) := by
    simpa using Finset.sum_le_sum (hin i)
  have h₁ := ((ht.poincare i).matrix (P i)).trans (mul_le_mul_of_nonneg_left h hc)
  linarith [mul_le_mul_of_nonneg_right (ht.count i) (show 0 ≤ C*r*κ by positivity)]

theorem ClusterTests.gram_lower (ht : ClusterTests T C D)
    (X : Fin k → Fin k → Block K m r) (hr : 0 < r) (he : 0 ≤ ε)
    (hx : ∀ i j, i ≠ j → (X i j)ᴴ * X i j = 1)
    (hin : ∀ i e, e ∈ T i → ‖(X i e.1)ᴴ * X i e.2 - 1‖ ≤ ε)
    (hout : ∀ i j, i ≠ j → (X i j)ᴴ * X j i = 0) :
    (k:ℝ)*r / (1 + (k-1:ℝ) * (24*C*D*ε)) ≤ m := by
  rw [show 24*C*D*ε = 6*(C*D*(4*ε))+3*0 by ring]
  apply ht.lower (fun i j => X i j * (X i j)ᴴ) hr (by positivity) le_rfl
  · exact fun i j h => frame_projection (hx i j h)
  · intro i e hem
    obtain ⟨ha,hb⟩ := ht.endpoints i e hem
    exact gram_error (hx _ _ ha) (hx _ _ hb) (hin i e hem)
  · intro i j h
    rw [frame_overlap (hx i j h),hout i j h,mul_zero,(energy_zero _).mpr rfl]

/-- A lower bound from the squared Frobenius norms of the overlap blocks. -/
theorem ClusterTests.overlap_lower (ht : ClusterTests T C D)
    (X : Fin k → Fin k → Block K m r) (hr : 0 < r) (he : 0 ≤ ε)
    (hx : ∀ i j, i ≠ j → (X i j)ᴴ * X i j = 1)
    (hin : ∀ i e, e ∈ T i → (r:ℝ)*(1-ε) ≤ energy ((X i e.1)ᴴ * X i e.2))
    (hout : ∀ i j, i ≠ j → energy ((X i j)ᴴ * X j i) = 0) :
    (k:ℝ)*r / (1 + (k-1:ℝ) * (12*C*D*ε)) ≤ m := by
  rw [show 12*C*D*ε = 6*(C*D*(2*ε))+3*0 by ring]
  apply ht.lower (fun i j => X i j * (X i j)ᴴ) hr (by positivity) le_rfl
  · exact fun i j h => frame_projection (hx i j h)
  · intro i e hem
    obtain ⟨ha,hb⟩ := ht.endpoints i e hem
    obtain ⟨hp,h₁⟩ := frame_projection (hx _ _ ha)
    obtain ⟨hq,h₂⟩ := frame_projection (hx _ _ hb)
    rw [energy_diff,projection_energy hp,projection_energy hq,h₁,h₂,frame_overlap (hx _ _ ha)]
    linarith [hin i e hem]
  · intro i j h
    rw [frame_overlap (hx i j h),hout i j h,mul_zero]

theorem standardFrame_cross (K : Type) [RCLike K] (r : ℕ) (i j : Fin k) :
    (standardFrame K r i)ᴴ * standardFrame K r j = if i = j then 1 else 0 := by
  ext a b
  by_cases he : i = j
  · subst j
    simp [standardFrame,Matrix.mul_apply,Matrix.one_apply,eq_comm]
  · simp [standardFrame,Matrix.mul_apply,he]

end BoundaryDomains.Bounds
