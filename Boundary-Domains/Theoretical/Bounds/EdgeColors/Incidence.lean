import Statement.Bounds.Bridge.LocalEdges

/-! # The two ends of an oriented edge -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem soft_iff {u v : V} : v ∈ soft G u ↔ v ∈ G.adj u ∧ G.fixed u v = false :=
  mem_filter

theorem soft_reverse {u v : V} (hv : v ∈ soft G u) : u ∈ soft G v :=
  soft_iff.mpr ⟨G.symmetric u v (soft_iff.mp hv).1,
    (G.fixed_symm v u).trans (soft_iff.mp hv).2⟩

theorem adj_ne {u v : V} (hv : v ∈ G.adj u) : u ≠ v :=
  fun e => G.loopless u (by rwa [← e] at hv)

variable [Fintype V] {e f : ↥(edges G)} {u v : V}

theorem side (e : ↥(edges G)) :
    e.val.2 ∈ soft G e.val.1 ∧ Fintype.equivFin V e.val.1 < Fintype.equivFin V e.val.2 :=
  (mem_filter.mp e.property).2

theorem distinct (e : ↥(edges G)) : e.val.1 ≠ e.val.2 :=
  adj_ne (soft_iff.mp (side e).1).1

theorem incident_iff : e ∈ incident G u ↔ e.val.1 = u ∨ e.val.2 = u := by
  simp [incident]

theorem other_mem (he : e ∈ incident G u) : other e u ∈ soft G u := by
  rcases incident_iff.mp he with rfl|rfl
  · simpa [other] using (side e).1
  · simpa [other,distinct e] using soft_reverse (side e).1

theorem ends (he : e ∈ incident G u) :
    (e.val.1 = u ∧ e.val.2 = other e u) ∨ (e.val.1 = other e u ∧ e.val.2 = u) := by
  rcases incident_iff.mp he with rfl|rfl
  · exact Or.inl ⟨rfl,by simp [other]⟩
  · exact Or.inr ⟨by simp [other,distinct e],rfl⟩

theorem across (huv : u ≠ v) (hu : e ∈ incident G u) :
    e ∈ incident G v ↔ other e u = v := by
  rw [incident_iff]
  rcases ends hu with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb,huv]

end BoundaryDomains.Bounds.Bridge
