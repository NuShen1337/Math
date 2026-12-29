import Statement.Bounds.Bridge.PortColumnData
import Theoretical.Bounds.EdgeColors.Incidence

/-! # Two hard ports per group and at most twenty soft neighbors per column -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

variable {u v : V × Fin r}

theorem hard_iff {x y : V} : y ∈ hardSet G x ↔ y = x ∨ (y ∈ G.adj x ∧ G.fixed x y = true) := by
  simp [hardSet]

theorem hard_group {x y : V} (h : y ∈ hardSet G x) : G.group x = G.group y := by
  rcases hard_iff.mp h with rfl|⟨ha,hf⟩
  · rfl
  · exact G.hard x y ha hf

theorem hard_card (G : Test V 2 21) (v : V) : (hardSet G v).card ≤ 2 := by
  apply le_trans _ (G.size v)
  apply card_le_card
  intro u hu
  rw [hard_group hu]
  exact G.member u

theorem colAdj_iff :
    v ∈ colAdj G u ↔ v ≠ u ∧ (v.1 ∈ hardSet G u.1 ∨ v.1 ∈ Bridge.soft G u.1 ∧ v.2 = u.2) := by
  simp only [colAdj,mem_erase,mem_union,mem_product,mem_univ,and_true,mem_singleton]

theorem colAdj_reverse (h : v ∈ colAdj G u) : u ∈ colAdj G v := by
  obtain ⟨hn,h⟩ := colAdj_iff.mp h
  refine colAdj_iff.mpr ⟨hn.symm,?_⟩
  rcases h with hh|⟨hs,he⟩
  · left
    rw [hard_iff] at hh ⊢
    exact hh.imp Eq.symm (fun h => ⟨G.symmetric _ _ h.1,(G.fixed_symm _ _).trans h.2⟩)
  · exact Or.inr ⟨soft_reverse hs,he.symm⟩

theorem colAdj_bound (hs : ∀ x, (Bridge.soft G x).card ≤ 20) (u : V × Fin r) :
    (colAdj G u).card ≤ 2*r-1+20 := by
  have hm : u ∈ hardSet G u.1 ×ˢ (univ : Finset (Fin r)) :=
    mem_product.mpr ⟨mem_insert_self _ _,mem_univ _⟩
  unfold colAdj
  rw [card_erase_of_mem (mem_union_left _ hm)]
  have hu := card_union_le (hardSet G u.1 ×ˢ (univ : Finset (Fin r)))
    (Bridge.soft G u.1 ×ˢ {u.2})
  rw [card_product,card_product,card_univ,Fintype.card_fin,card_singleton,mul_one] at hu
  have hh := Nat.mul_le_mul_right r (hard_card G u.1)
  have := hs u.1
  omega

end BoundaryDomains.Bounds.Port
