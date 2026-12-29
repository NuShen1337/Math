import Paper.Bounds.Frames.SymmetricFrames

/-! # One coefficient in the exact local interval for both orientations -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {K : Type} [RCLike K] {d m : ℕ} {r : V → ℕ}

theorem orientation_unique {X : Frames K d r} {Y : Frames K m r}
    {u v : V} {a b : ℝ} (hne : cross X (u,v) ≠ 0)
    (ha : cross Y (u,v) = a • cross X (u,v))
    (hb : cross Y (v,u) = b • cross X (v,u)) : a = b := by
  have hz : (a-b) • cross X (u,v) = 0 := by rw [sub_smul,← ha,← reverse_cross hb,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne)

theorem orientation_choice (X : Frames K d r) (Y : Frames K m r)
    (S : V → Finset V) (T : Finset (V × V)) (t : Coefficients V)
    (ht : ∀ e ∈ T, radialFloor m (load r S e.1) (load r S e.2) ≤ t e ∧ t e ≤ 1 ∧
      cross Y e = t e • cross X e) :
    ∃ θ : Coefficients V, (∀ u v, θ (u,v) = θ (v,u)) ∧
      ∀ e ∈ T, radialFloor m (load r S e.1) (load r S e.2) ≤ θ e ∧ θ e ≤ 1 ∧
        cross Y e = θ e • cross X e ∧ (cross X e ≠ 0 → θ e = t e) := by
  classical
  let p : Coefficients V := fun e => if e ∈ T then t e else t e.swap
  refine ⟨fun e => (p e + p e.swap)/2,fun u v => ?_,?_⟩
  · simp only [Prod.swap_prod_mk,add_comm]
  rintro ⟨u,v⟩ h
  obtain ⟨hl,hu,he⟩ := ht _ h
  have hr : radialFloor m (load r S u) (load r S v) ≤ p (v,u) ∧ p (v,u) ≤ 1 ∧
      cross Y (v,u) = p (v,u) • cross X (v,u) := by
    by_cases hs : (v,u) ∈ T
    · have hf : radialFloor m (load r S u) (load r S v) =
          radialFloor m (load r S v) (load r S u) := by
        simp only [radialFloor,max_comm (load r S u : ℝ),min_comm (load r S u : ℝ)]
      rw [show p (v,u) = t (v,u) by simp [p,hs],hf]
      exact ht (v,u) hs
    · rw [show p (v,u) = t (u,v) by simp [p,hs]]
      exact ⟨hl,hu,reverse_cross he⟩
  obtain ⟨hl',hu',he'⟩ := hr
  have h0 : p (u,v) = t (u,v) := by simp [p,h]
  simp only [Prod.swap_prod_mk,h0]
  refine ⟨by linarith only [hl,hl'],by linarith only [hu,hu'],?_,fun hn => ?_⟩
  · rw [div_eq_inv_mul,mul_smul,add_smul,← he,← reverse_cross he',
      ← two_smul ℝ,inv_smul_smul₀ (by norm_num)]
  · linarith only [orientation_unique hn he he']

theorem symmetric_local_frames [Fintype V] (X : Frames K d r) (hx : Ortho X)
    (S : V → Finset V) (T : Finset (V × V)) (hc : Covers S T)
    (hm : ∀ v, load r S v < m) :
    ∃ (Y : Frames K m r) (θ : Coefficients V), Ortho Y ∧
      (∀ u v, θ (u,v) = θ (v,u)) ∧
      ∀ e ∈ T, radialFloor m (load r S e.1) (load r S e.2) ≤ θ e ∧ θ e ≤ 1 ∧
        cross Y e = θ e • cross X e := by
  obtain ⟨Y,t,hy,ht⟩ := common_frames X hx S T hc hm
  obtain ⟨θ,hs,hθ⟩ := orientation_choice X Y S T t ht
  exact ⟨Y,θ,hy,hs,fun e h => ⟨(hθ e h).1,(hθ e h).2.1,(hθ e h).2.2.1⟩⟩

end BoundaryDomains.Bounds
