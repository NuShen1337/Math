import Paper.Bounds.SerialBounds.LocalGram
import Paper.Bounds.Sparse.SparseInput

/-! # Six separate tests force three orthogonal spaces -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Worst Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {K V : Type} [RCLike K] {s Δ d r k : ℕ} {z : ℝ}

theorem identity_cross {X Y : Block K d r} (hx : Xᴴ*X = 1) (hy : Yᴴ*Y = 1)
    (h : Xᴴ*Y = 1) : X = Y := by
  have hg := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one] at hg
  apply sub_eq_zero.mp
  have hz : (X-Y)ᴴ*(X-Y) = 0 := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hx,hy,h,hg,sub_self]
  have hn := l2_opNorm_conjTranspose_mul_self (X-Y)
  rw [hz,norm_zero] at hn
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hn.symm)

theorem full_clusters (K : Type) [RCLike K] (hk : 2 ≤ k) (hr : 0 < r) :
    IsLeast {m | ∃ X : Fin k → Fin k → Block K m r,
      (∀ i j, i ≠ j → (X i j)ᴴ * X i j = 1) ∧
      (∀ i j, i ≠ j → (X i j)ᴴ * X j i = 0) ∧
      ∀ i j l, i ≠ j → i ≠ l → j ≠ l → (X i j)ᴴ * X i l = 1} (k*r) := by
  constructor
  · refine ⟨fun i _ => standardFrame K r i,?_,?_,?_⟩
    · intro i j _
      simp [standardFrame_cross]
    · intro i j hij
      simp [standardFrame_cross,hij]
    · intro i j l _ _ _
      simp [standardFrame_cross]
  · rintro m ⟨X,hx,ho,hi⟩
    obtain ⟨T,ht,_,hT⟩ := Expanders.clusters hk
    have h : (k:ℝ)*r / (1 + (k-1:ℝ)*(24*4000*20*0)) ≤ m := by
      refine hT.gram_lower X hr le_rfl hx ?_ ho
      intro i e he
      obtain ⟨hj,hl⟩ := hT.endpoints i e he
      rw [hi _ _ _ hj hl (ht _ _ he).ne,sub_self,norm_zero]
    simp only [mul_zero,add_zero,div_one] at h
    exact_mod_cast h

theorem six_ports (K : Type) [RCLike K] (hr : 0 < r) :
    (off 3).card = 6 ∧
    (∀ H : Block K r r, H = 0 ∨ H = 1 →
      ∃ X Y : Block K (2*r) r, Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ Xᴴ * Y = H) ∧
    IsLeast {m | ∃ X : Fin 3 → Fin 3 → Block K m r,
      (∀ i j, i ≠ j → (X i j)ᴴ * X i j = 1) ∧
      (∀ i j, i ≠ j → (X i j)ᴴ * X j i = 0) ∧
      ∀ i j l, i ≠ j → i ≠ l → j ≠ l → (X i j)ᴴ * X i l = 1} (3*r) :=
  ⟨port_count 3,edge_by_edge K r,full_clusters K (by decide) hr⟩

end BoundaryDomains.Bounds.Sparse
