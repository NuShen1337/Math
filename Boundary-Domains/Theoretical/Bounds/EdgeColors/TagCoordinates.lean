import Theoretical.Bounds.EdgeColors.ConflictBound

/-! # Reading a color coordinate from either of two tested vertices -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable [Fintype V] {u v : V} {c : ↥(edges G) → Fin q}

theorem tag_apply (hc : separates G c) (huv : u = v ∨ v ∈ G.adj u)
    (e : ↥(edges G)) (he : e ∈ incident G u) (δ : V → V → ℝ) (h : ℝ) :
    tag G δ h c v (c e) = if e ∈ incident G v then amp δ h v e else 0 := by
  simp only [tag,PiLp.toLp_apply]
  by_cases hem : e ∈ incident G v
  · rw [sum_eq_single_of_mem e hem]
    · simp [hem]
    · intro f hf hne
      exact ite_eq_right (fun hfe => hne (hc u v huv e he f hf hfe.symm).symm)
  · rw [ite_eq_right hem]
    apply sum_eq_zero
    intro f hf
    exact ite_eq_right (fun (hfe : c f = c e) => hem ((hc u v huv e he f hf hfe.symm).symm ▸ hf))

theorem tag_right (u : V) (c : ↥(edges G) → Fin q) (δ : V → V → ℝ) (h : ℝ) (y : Space q) :
    ⟪tag G δ h c u,y⟫_ℝ = ∑ e ∈ incident G u, amp δ h u e * y (c e) := by
  simp only [PiLp.inner_apply,Real.inner_apply]
  change (∑ i, (∑ e ∈ incident G u, if c e = i then amp δ h u e else 0) * y i) = _
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [ite_mul]

theorem tag_self (hc : separates G c) (u : V) (δ : V → V → ℝ) (h : ℝ) :
    ‖tag G δ h c u‖^2 = ∑ e ∈ incident G u, (amp δ h u e)^2 := by
  rw [← real_inner_self_eq_norm_sq,tag_right]
  apply sum_congr rfl
  intro e he
  rw [tag_apply hc (.inl rfl) e he,ite_eq_left he,sq]

end BoundaryDomains.Bounds.Bridge
