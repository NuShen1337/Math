import Statement.Bounds.Bridge.DistanceTests
import Theoretical.Bounds.Labels.AnchorPlane
import Theoretical.Bounds.Labels.CenteredSum

/-! # Regular simplices in exactly the number of coordinates charged -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem simplex_exists (hp : 1 < p) : ∃ A : Fin p → Space (p-1), simplexForm A := by
  have hn : Fintype.card (Fin p) = p-1+1 := by rw [Fintype.card_fin]; omega
  obtain ⟨f,hf,_⟩ := simplex_coordinates hn
  refine ⟨fun i => f (vertex (p-1) i),fun i j => ?_⟩
  rw [hf _ (vertex_plane _ _) _ (vertex_plane _ _),vertex_gram (by omega) hn i j,
    Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  by_cases h : i = j <;> simp [h]

theorem axes_card (d χ q : ℕ) (hp : 1 ≤ p) :
    Fintype.card (Axes d p χ q) = d + 2*p*χ + q := by
  simp only [Axes,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have he : p-1+1 = p := by omega
  calc
    _ = d + 2*(p-1+1)*χ + q := by ring
    _ = _ := by rw [he]

theorem fresh_coordinates (d χ q : ℕ) (hp : 1 ≤ p) :
    Nonempty (EuclideanSpace ℝ (Axes d p χ q) ≃ₗᵢ[ℝ] Space (d + 2*p*χ + q)) :=
  coordinates (by rw [finrank_euclideanSpace,axes_card _ _ _ hp])

theorem neighbor_iff {u v : V × Label p} :
    v ∈ neighbors G p u ↔ v ≠ u ∧ (v.1 = u.1 ∨ v.1 ∈ G.adj u.1) := by
  simp [neighbors]

theorem neighbor_degree (G : Test V s Δ) (u : V × Label p) :
    (neighbors G p u).card ≤ 2*p*(Δ+1)-1 := by
  unfold neighbors
  rw [card_erase_of_mem (mem_product.mpr ⟨mem_insert_self _ _,mem_univ _⟩),card_product,
    card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _
    ((card_insert_le _ _).trans (Nat.add_le_add_right (G.degree _) 1))) _

end BoundaryDomains.Bounds.Bridge
