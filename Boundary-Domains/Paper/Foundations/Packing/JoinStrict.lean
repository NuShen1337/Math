import Paper.Foundations.Packing.JoinBounds

/-! # Orthogonal supports for the two sides of a strict join -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W : Type*} {d : ℕ} {P : Table V d} {Q : Table W d}
  {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff} {z r w a b : ℝ}

theorem exact_split (hp : ∀ i, IsProjection (P i)) (hx : ∀ i j, P i * Q j = 0) :
    ∃ E : Square d, IsProjection E ∧ (∀ i, E*P i = 0) ∧ ∀ j, E*Q j = Q j := by
  let S := ⨅ i, (P i).mulVecLin.ker
  obtain ⟨E,he,hE⟩ := projection_onto S
  refine ⟨E,he,fun i => ?_,fun j => he.mul_eq_of_range ?_⟩
  · have h : P i * E = 0 := by
      refine ext_of_mulVec_single fun k => ?_
      rw [← mulVec_mulVec,zero_mulVec]
      have hi : E *ᵥ Pi.single k 1 ∈ S := by rw [← hE]; exact ⟨_,rfl⟩
      exact (iInf_le (fun i => (P i).mulVecLin.ker) i) hi
    have ht := congrArg Matrix.conjTranspose h
    rwa [conjTranspose_mul,he.hermitian,(hp i).hermitian,conjTranspose_zero] at ht
  · rw [hE]
    refine le_iInf fun i => ?_
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,hx,zero_mulVec]

variable [Fintype V] [Fintype W]

/-- The cap on each side is normalized only by the dimension that side
uses. The loss parameter is allowed to vanish identically. -/
theorem join_split_bound {T : Table (V ⊕ W) d} {E : Square d}
    (hp : Fits F (graphJoin G H).Adj z T) (hd : 0 < d)
    (he : IsProjection E) (hr : r < 1)
    (hl : ∀ i, ‖(1-E) * T (.inl i)‖ ≤ r) (hh : ∀ j, ‖E * T (.inr j)‖ ≤ r)
    (ha : envelope .complex G.Adj ((z+r^2)/(1-r^2)) ≤ a)
    (hb : envelope .complex H.Adj ((z+r^2)/(1-r^2)) ≤ b) :
    score T ≤ max a b := by
  obtain ⟨h₁,h₂,_⟩ := fits_join_iff.mp hp
  have hu := (corner_bound he h₁ hl hr).trans
    (mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ b)) (Nat.cast_nonneg _))
  have hv := (corner_bound (Residual.complement he) h₂
    (fun j => by rw [sub_sub_cancel]; exact hh j) hr).trans
    (mul_le_mul_of_nonneg_right (hb.trans (le_max_right a _)) (Nat.cast_nonneg _))
  rw [score,join_rank,Nat.cast_add,div_le_iff₀ (by positivity : (0:ℝ)<d)]
  have hsum := add_le_add hu hv
  rwa [← mul_add,← Nat.cast_add E.rank (1-E).rank,Residual.complement_rank he] at hsum

theorem strict_join (G : SimpleGraph V) (H : SimpleGraph W) :
    strict .complex (graphJoin G H).Adj = max (strict .complex G.Adj) (strict .complex H.Adj) := by
  refine le_antisymm (envelope_le le_rfl ?_) (join_lower _ _ _ le_rfl)
  intro d hd T ht
  obtain ⟨h₁,_,hc⟩ := fits_join_iff.mp ht
  obtain ⟨E,he,hi,hj⟩ := exact_split (Q := fun j => T (.inr j)) h₁.proj
    (fun i j => norm_le_zero_iff.mp (hc i j))
  refine join_split_bound ht hd (Residual.complement he) zero_lt_one ?_ ?_ ?_ ?_
  · intro i
    rw [sub_sub_cancel,hi,norm_zero]
  · intro j
    rw [Matrix.sub_mul,Matrix.one_mul,hj,sub_self,norm_zero]
  · simp [strict]
  · simp [strict]

end BoundaryDomains
