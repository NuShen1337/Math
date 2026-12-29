import Theoretical.Bounds.PortTests.PortDegree

/-! # A fixed column graph with exact hard and soft neighborhoods -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem build_lift (r : ℕ) (hs : ∀ x, (Bridge.soft G x).card ≤ 20) :
    ∃ H : Test (V × Fin r) (2*r) (2*r-1+20), lifts G H := by
  refine ⟨⟨colAdj G,fun u => G.group u.1 ×ˢ univ,
    fun u v => decide (u.1 = v.1) || G.fixed u.1 v.1,
    fun u => notMem_erase _ _,fun _ _ => colAdj_reverse,?_,colAdj_bound hs,
    fun u => mem_product.mpr ⟨G.member _,mem_univ _⟩,?_,?_⟩,fun _ => rfl,fun _ _ => rfl⟩
  · intro u v
    rw [G.fixed_symm,eq_comm (a := u.1)]
  · intro u
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right r (G.size _)
  · intro u v hv hf
    have hm : v.1 ∈ hardSet G u.1 := by
      rcases (colAdj_iff.mp hv).2 with h|⟨h,_⟩
      · exact h
      · simp [(soft_iff.mp h).2] at hf
        exact hard_iff.mpr (.inl hf.symm)
    rw [hard_group hm]

variable {u v : V × Fin r}

theorem is_hard (h : lifts G H) :
    H.fixed u v = true ↔ u.1 = v.1 ∨ G.fixed u.1 v.1 = true := by
  simp [h.2]

theorem test_iff (h : lifts G H) :
    v ∈ H.adj u ↔ v ≠ u ∧ (v.1 = u.1 ∨ (v.1 ∈ G.adj u.1 ∧
      (G.fixed u.1 v.1 = true ∨ v.2 = u.2))) := by
  rw [h.1,colAdj_iff,hard_iff,soft_iff]
  cases G.fixed u.1 v.1 <;> simp

theorem soft_count (h : lifts G H) (hs : ∀ x, (Bridge.soft G x).card ≤ 20)
    (u : V × Fin r) : (Bridge.soft H u).card ≤ 20 := by
  have hsub : Bridge.soft H u ⊆ Bridge.soft G u.1 ×ˢ {u.2} := by
    intro v hv
    obtain ⟨hm,hf⟩ := soft_iff.mp hv
    have hn : ¬ H.fixed u v = true := by simp [hf]
    rw [is_hard h] at hn
    rcases ((test_iff h).mp hm).2 with he|⟨ha,hd⟩
    · exact (hn (.inl he.symm)).elim
    have hn' : G.fixed u.1 v.1 ≠ true := fun he => hn (.inr he)
    exact mem_product.mpr ⟨soft_iff.mpr ⟨ha,Bool.eq_false_iff.mpr hn'⟩,
      mem_singleton.mpr (hd.resolve_left hn')⟩
  apply (card_le_card hsub).trans
  rw [card_product,card_singleton,mul_one]
  exact hs _

end BoundaryDomains.Bounds.Port
