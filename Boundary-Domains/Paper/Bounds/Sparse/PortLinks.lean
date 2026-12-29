import Statement.Bounds.Sparse.PortData
import Paper.Bounds.Sparse.ClusterBuild

/-! # A graph on ordered pairs with matching edges and at most twenty internal neighbors -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Simplex Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {k p d m r : ℕ} {K : Type} [RCLike K] {Φ γ ε : ℝ}
  {T : Fin k → Finset (Fin k × Fin k)} {a b : Fin k × Fin k}

theorem adjacent_iff (S : Finset (Fin k × Fin k)) (i j : Fin k) :
    i ∈ adjacents S j ↔ (j,i) ∈ S ∨ (i,j) ∈ S := by
  simp [adjacents]

theorem port_iff :
    b ∈ neighbors T a ↔ b = a.swap ∨
      (b.1 = a.1 ∧ ((a.2,b.2) ∈ T a.1 ∨ (b.2,a.2) ∈ T a.1)) := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨x,y⟩
  simp [neighbors,adjacent_iff,eq_comm,and_comm]

theorem port_symm (h : b ∈ neighbors T a) : a ∈ neighbors T b := by
  rw [port_iff] at h ⊢
  rcases h with rfl|⟨he,hh⟩
  · exact Or.inl (Prod.swap_swap _).symm
  · exact Or.inr ⟨he.symm,by rw [he]; exact hh.symm⟩

theorem port_valid (hT : ClusterTests T 4000 20)
    (ht : ∀ i e, e ∈ T i → e.1 < e.2)
    (ha : a ∈ off k) (h : b ∈ neighbors T a) : b ∈ off k ∧ a ≠ b := by
  have hn : a.1 ≠ a.2 := by simpa [off] using ha
  rw [port_iff] at h
  rcases h with rfl|⟨he,h|h⟩
  · exact ⟨by simpa [off] using hn.symm,fun he => hn (congrArg Prod.fst he)⟩
  · have h₁ : a.1 ≠ b.2 := (hT.endpoints _ _ h).2
    have h₂ : a.2 < b.2 := ht _ _ h
    exact ⟨by simp [off,he,h₁],fun h => h₂.ne (congrArg Prod.snd h)⟩
  · have h₁ : a.1 ≠ b.2 := (hT.endpoints _ _ h).1
    have h₂ : b.2 < a.2 := ht _ _ h
    exact ⟨by simp [off,he,h₁],fun h => h₂.ne' (congrArg Prod.snd h)⟩

theorem internal_count (S : Finset (Fin k × Fin k)) (j : Fin k) :
    ((adjacents S j).card:ℝ) ≤ ∑ e ∈ S, (mark {e.1} j + mark {e.2} j) := by
  have h : (adjacents S j).card ≤ (S.filter (fun e => e.1=j)).card +
      (S.filter (fun e => e.2=j)).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  simp only [mark,mem_singleton,sum_add_distrib,eq_comm (a := j),sum_boole]
  exact_mod_cast h

theorem port_degree (hx : ∀ i, Expansion (partners i) (T i) (1/10) 20)
    (ha : a ∈ off k) : (neighbors T a).card ≤ 21 := by
  have hj : a.2 ∈ partners a.1 := by simpa [partners,off,ne_comm] using ha
  have ht := (internal_count _ _).trans ((hx a.1).degree a.2 hj)
  have h : (adjacents (T a.1) a.2).card ≤ 20 := by exact_mod_cast ht
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans h) 1)

end BoundaryDomains.Bounds.Sparse
