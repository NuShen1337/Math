import Theoretical.Bounds.SpectralBounds.GramMass
import Theoretical.Inverse.Forms.CommonGram
import Theoretical.Bounds.Weights.GramLower
import Paper.Foundations.Resources.Queries

/-! # Strict witnesses over the prescribed coefficient field -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem field_factor (hH : H.PosSemidef) (hf : ∀ i j, F.admits (H i j)) :
    ∃ m : ℕ, ∃ Y : Block ℂ m n, (∀ i j, F.admits (Y i j)) ∧ Yᴴ*Y = H := by
  obtain ⟨X,hX,hg⟩ := gram_factor hH hf
  let tag : Fin (Factor.copies F) := ⟨0,copies_pos F⟩
  let Y := X.submatrix id fun j => finProdFinEquiv (j,tag)
  refine ⟨_,Y,fun _ _ => hX _ _,?_⟩
  ext i j
  change (Xᴴ*X) (finProdFinEquiv (i,tag)) (finProdFinEquiv (j,tag)) = _
  rw [hg,← repeat_eq,repeat_entry,ite_eq_left rfl]

theorem expanded_blocks (g : Gram F E) :
    let k := Factor.copies F
    ∃ X : Frames ℂ (g.mat.rank*k) (fun v => g.widths v*k),
      (∀ v i j, F.admits (X v i j)) ∧ (∀ v, (X v)ᴴ*X v = 1) ∧
      (∀ v u, E v u → (X v)ᴴ * X u = 0) := by
  let k := Factor.copies F
  obtain ⟨Y,hY,hg⟩ := gram_factor g.psd g.entries
  let J := insertBlock g.labels
  let X := fun v => Y * repeatMap k (J v)
  have he (v u : V) :
      (X v)ᴴ * X u = repeatMap k (block ℂ g.labels v u g.mat) := by
    simp only [X,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Yᴴ Y,hg]
    rw [← repeat_eq,← repeat_star,← repeat_mul,← repeat_mul,restrict_both]
  refine ⟨X,fun v => Coeff.product hY (repeat_field k (insert_field F g.labels v)),?_,?_⟩
  · intro v
    rw [he,g.identity,repeat_one]
  · intro v u hvu
    rw [he,g.edges v u hvu]
    ext i j
    obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective j
    simp [repeat_entry]

variable [Fintype V]

theorem strict_table (g : Gram F E) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Table V d, Fits F E 0 P ∧ score P = ratio g 0 := by
  obtain ⟨X,hX,hi,he⟩ := expanded_blocks g
  have hm := above_pos g zero_lt_one
  rw [above_zero] at hm
  have hk := copies_pos F
  refine ⟨g.mat.rank*Factor.copies F,Nat.mul_pos hm hk,fun v => X v*(X v)ᴴ,
    ⟨fun v => (frame_projection (hi v)).1,fun v => Coeff.product (hX v)
      (fun i j => Coeff.conj (hX v j i)),?_⟩,?_⟩
  · intro v u h
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (X v)ᴴ (X u),he _ _ h,
      Matrix.mul_zero,Matrix.zero_mul,norm_zero]
  · have hn : ∀ v, (X v*(X v)ᴴ).rank = g.widths v*Factor.copies F :=
      fun v => (frame_projection (hi v)).2
    simp only [score,totalRank,hn,← Finset.sum_mul,size_sum g.labels,
      ratio,above_zero,Nat.cast_mul]
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hk.ne')

theorem strict_ratio (g : Gram F E) : ratio g 0 ≤ strict F E := by
  obtain ⟨d,hd,P,hp,hv⟩ := strict_table g
  exact ((reaches_iff hd le_rfl).mp ⟨hd,P,hp,hv.ge⟩).trans
    (optimum_le_envelope F E hd le_rfl)

end BoundaryDomains.Bounds.Spectral
