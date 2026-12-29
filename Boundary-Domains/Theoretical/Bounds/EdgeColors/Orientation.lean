import Theoretical.Bounds.EdgeColors.Incidence

/-! # Every soft neighbor gives precisely one incident edge -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable [Fintype V] {e f : ↥(edges G)} {u v : V}

theorem no_reverse (e f : ↥(edges G)) (h₁ : e.val.1 = f.val.2)
    (h₂ : e.val.2 = f.val.1) : False := by
  have h₃ := (side e).2
  rw [h₁,h₂] at h₃
  exact (side f).2.not_ge h₃.le

theorem other_inj (he : e ∈ incident G u) (hf : f ∈ incident G u)
    (h : other e u = other f u) : e = f := by
  rcases ends he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases ends hf with ⟨hc,hd⟩|⟨hc,hd⟩
  · exact Subtype.ext (Prod.ext (ha.trans hc.symm) (hb.trans (h.trans hd.symm)))
  · exact (no_reverse e f (ha.trans hd.symm) (hb.trans (h.trans hc.symm))).elim
  · exact (no_reverse e f (ha.trans (h.trans hd.symm)) (hb.trans hc.symm)).elim
  · exact Subtype.ext (Prod.ext (ha.trans (h.trans hc.symm)) (hb.trans hd.symm))

theorem orient (hv : v ∈ soft G u) : ∃ e ∈ incident G u, other e u = v := by
  have hn := adj_ne (soft_iff.mp hv).1
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne hn) with h₁|h₁
  · let e : ↥(edges G) := ⟨(u,v),mem_filter.mpr ⟨mem_univ _,hv,h₁⟩⟩
    exact ⟨e,incident_iff.mpr (.inl rfl),by simp [e,other]⟩
  · let e : ↥(edges G) := ⟨(v,u),mem_filter.mpr ⟨mem_univ _,soft_reverse hv,h₁⟩⟩
    exact ⟨e,incident_iff.mpr (.inr rfl),by simp [e,other,hn.symm]⟩

theorem incident_card (G : Test V s Δ) (u : V) : (incident G u).card = (soft G u).card := by
  exact card_bij (fun e _ => other e u) (fun _ he => other_mem he)
    (fun _ he _ hf h => other_inj he hf h) (fun _ h => by
      obtain ⟨e,he,he'⟩ := orient h
      exact ⟨e,he,he'⟩)

end BoundaryDomains.Bounds.Bridge
