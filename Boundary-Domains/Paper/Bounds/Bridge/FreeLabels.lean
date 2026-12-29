import Paper.Bounds.Bridge.BridgeBounds

/-! # The distance comparison on a graph with arbitrary hard edges -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} [Fintype V] {n Δ χ r : ℕ} {Φ : ℝ}

/-- Use one auxiliary group for the entire input. Its size has no role
in the distance estimate. Off the edge set the labels can be ignored. -/
theorem arbitrary_labels (N : V → Finset V) (hard : V → V → Bool)
    (h0 : ∀ u, u ∉ N u) (hs : ∀ u v, v ∈ N u → u ∈ N v)
    (hf : ∀ u v, v ∈ N u → hard u v = hard v u)
    (hΔ : ∀ u, (N u).card ≤ Δ)
    (hr : ∀ u, ((N u).filter fun v => hard u v = false).card ≤ r)
    (c : V → Fin χ) (hc : ∀ u v, v ∈ N u → c u ≠ c v) :
    ∃ G : Test V (Fintype.card V) Δ, G.adj = N ∧
      (∀ u v, v ∈ N u → G.fixed u v = hard u v) ∧
      ∀ (x : V → Space n) (δ ε : V → V → ℝ), 1 < Φ → (∀ v, ‖x v‖ = 1) →
        deltaOK G ε → (∀ u v, v ∈ N u → ε u v ≤ 1) → deltaOK G δ →
        budget G δ ε (height Φ) (width Φ) →
        let D := distances G (targetGram x) ε (width Φ) (height Φ)
        let L := innerOrders G (targetGram x) (readError (height Φ) ε)
        let U := innerOrders G (targetGram x) δ
        sInf L ∈ L ∧ sInf U ∈ U ∧ sInf D ∈ D ∧ sInf L ≤ sInf D ∧
          sInf D ≤ sInf U + 2*width Φ*χ + 2*(Δ+1)*r := by
  let f := fun u v => if v ∈ N u then hard u v else false
  have he : ∀ u v, f u v = f v u := by
    intro u v
    by_cases hv : v ∈ N u
    · simp [f,hv,hs u v hv,hf u v hv]
    simp [f,hv,mt (hs v u) hv]
  let G : Test V (Fintype.card V) Δ :=
    ⟨N,fun _ => univ,f,h0,hs,he,hΔ,fun _ => mem_univ _,
      fun _ => card_univ.le,fun _ _ _ _ => rfl⟩
  have hsoft (u) : (soft G u).card ≤ r := by
    have hh : soft G u = (N u).filter fun v => hard u v = false := by
      ext v
      simp only [soft,mem_filter,G,f]
      by_cases hv : v ∈ N u <;> simp [hv]
    rw [hh]
    exact hr u
  refine ⟨G,rfl,fun u v h => ite_eq_left h,?_⟩
  intro x δ ε hΦ hx he he' hd hb D L U
  obtain ⟨hm,hl,hu⟩ := common_bounds hΦ hx he he' hd hsoft hb c hc
  obtain ⟨hh,hh',_⟩ := height_bounds hΦ
  have hl' := read_orders (width_bounds hΦ).1 hh hh' (target_bound hx) he he' hm
  exact ⟨Nat.sInf_mem ⟨_,hl'⟩,Nat.sInf_mem ⟨n,input_gram hx hd⟩,hm,hl,hu⟩

end BoundaryDomains.Bounds.Bridge
