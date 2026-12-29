import Theoretical.Bounds.Compression.FrameCoordinates

/-! # A single contraction for each undirected pair -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {V W : Type*} {m d B : ℕ} {s : W → ℕ} {r : V → ℕ}
  {η : ℝ}

theorem reverse_cross {X : Frames K d r} {Y : Frames K m r} {u v : V} {t : ℝ}
    (h : cross Y (u,v) = t • cross X (u,v)) :
    cross Y (v,u) = t • cross X (v,u) := by
  have he := congrArg Matrix.conjTranspose h
  simpa only [cross,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_smul,star_trivial] using he

/-- Symmetrizing does not require a nonzero entry in a cross block. -/
theorem symmetric_frames [Fintype W] (Z : Frames K d s) (hz : Ortho Z)
    (S : W → Finset W) (T : Finset (W × W)) (hc : Covers S T)
    (hb : ∀ w, load s S w ≤ B) (heta : 0 < η) (hm : (B : ℝ)*(1+1/η) ≤ m) :
    ∃ (Y : Frames K m s) (θ : Coefficients W), Ortho Y ∧
      (∀ i j, θ (i,j) = θ (j,i)) ∧
      ∀ e ∈ T, 1-η ≤ θ e ∧ θ e ≤ 1 ∧ cross Y e = θ e • cross Z e := by
  classical
  by_cases hzB : B = 0
  · have hs (i : W) : s i = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (hc.1 i)).trans
        ((hb i).trans_eq hzB))
    have hem (i : W) : IsEmpty (Fin (s i)) := by rw [hs]; infer_instance
    refine ⟨fun _ => 0, fun _ => 1, ?_,fun _ _ => rfl,fun e _ => ⟨by linarith,le_rfl,?_⟩⟩
    · intro i
      ext k; exact (hem i).false k |>.elim
    · ext k; exact (hem e.1).false k |>.elim
  obtain ⟨hgt,hw⟩ := budget_window heta (Nat.pos_of_ne_zero hzB) hm
  let T' := T ∪ T.image Prod.swap
  have hc' : Covers S T' := by
    refine ⟨hc.1,fun e h => ?_⟩
    rcases Finset.mem_union.mp h with h|h
    · exact hc.2 _ h
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (hc.2 x hx).symm
  obtain ⟨Y,t,hy,ht⟩ := common_frames Z hz S T' hc' (fun w => (hb w).trans_lt hgt)
  have lower (e) (he : e ∈ T') : 1-η ≤ t e :=
    (sub_le_sub_left hw 1).trans ((radialFloor_uniform (hb _) (hb _) hgt).trans
      (ht e he).1)
  refine ⟨Y,fun e => (t e + t e.swap) / 2,hy,fun i j => ?_,?_⟩
  · simp only [Prod.swap_prod_mk,add_comm]
  rintro ⟨i,j⟩ h
  have h₁ : (i,j) ∈ T' := Finset.mem_union_left _ h
  have h₂ : (j,i) ∈ T' := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.swap h)
  obtain ⟨_,u,p⟩ := ht _ h₁
  obtain ⟨_,v,q⟩ := ht _ h₂
  have q' := reverse_cross q
  simp only [Prod.swap_prod_mk]
  refine ⟨by linarith [lower _ h₁,lower _ h₂], by linarith, ?_⟩
  rw [div_eq_inv_mul,mul_smul,add_smul,← p,← q',← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

/-- Keeping the whole Gram matrix inside each group works for arbitrary
matrices. Single columns give the point version of the construction. -/
theorem grouped_blocks [Fintype W] (X : Frames K d r) (g : V → W)
    (S : W → Finset W) (T : Finset (W × W)) (hc : Covers S T)
    (hb : ∀ w, load (groupRank X g) S w ≤ B) (heta : 0 < η)
    (hm : (B : ℝ)*(1+1/η) ≤ m) :
    ∃ (Y : Frames K m r) (θ : Coefficients W),
      (∀ i j, θ (i,j) = θ (j,i)) ∧
      (∀ u v, g u = g v → cross Y (u,v) = cross X (u,v)) ∧
      ∀ u v, (g u,g v) ∈ T → 1-η ≤ θ (g u,g v) ∧ θ (g u,g v) ≤ 1 ∧
        cross Y (u,v) = θ (g u,g v) • cross X (u,v) := by
  obtain ⟨Z,L,hz,hx⟩ := group_coordinates X g
  obtain ⟨U,θ,hu,hs,hθ⟩ := symmetric_frames Z hz S T hc hb heta hm
  refine ⟨anchored U g L,θ,hs,?_,?_⟩
  · intro u v h
    have he : cross U (g u,g v) = cross Z (g u,g v) := by
      rw [h]; exact (hu _).trans (hz _).symm
    exact (anchored_cross U g L (u,v)).trans
      (by simp only [he]
          exact (anchored_cross Z g L (u,v)).symm.trans (congrArg (fun F => cross F (u,v)) hx))
  · intro u v h
    obtain ⟨hl,hr,he⟩ := hθ _ h
    refine ⟨hl,hr,(anchored_cross U g L (u,v)).trans ?_⟩
    simp only [he,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (θ (g u,g v) • ·) ((anchored_cross Z g L (u,v)).symm.trans
      (congrArg (fun F => cross F (u,v)) hx))

/-- Volume III, Theorem 4.1. The load uses the rank of each complete
group of input columns, with no additional factorization hypothesis. -/
theorem hard_group_frames [Fintype W] (X : Frames K d r) (hx : Ortho X)
    (g : V → W) (S : W → Finset W) (T : Finset (W × W)) (hc : Covers S T)
    (hb : ∀ w, load (groupRank X g) S w ≤ B) (heta : 0 < η) :
    ∃ (Y : Frames K ⌈(B : ℝ)*(1+1/η)⌉₊ r) (θ : Coefficients W),
      Ortho Y ∧ (∀ i j, θ (i,j) = θ (j,i)) ∧
      (∀ u v, g u = g v → cross Y (u,v) = cross X (u,v)) ∧
      ∀ u v, (g u,g v) ∈ T → 1-η ≤ θ (g u,g v) ∧ θ (g u,g v) ≤ 1 ∧
        cross Y (u,v) = θ (g u,g v) • cross X (u,v) := by
  obtain ⟨Y,θ,hs,h₀,h₁⟩ := grouped_blocks X g S T hc hb heta (Nat.le_ceil _)
  exact ⟨Y,θ,fun v => (h₀ v v rfl).trans (hx v),hs,h₀,h₁⟩

end BoundaryDomains.Bounds
