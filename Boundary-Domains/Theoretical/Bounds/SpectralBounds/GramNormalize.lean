import Theoretical.Bounds.SpectralBounds.GramMass

/-! # Normalizing the retained columns without any loss of dimension -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem inverse_estimate (ht : t < 1) (hb : ‖B-1‖ ≤ t) :
    IsUnit B.det ∧ ‖B⁻¹‖ ≤ 1/(1-t) := by
  rw [norm_sub_rev] at hb
  have hu : IsUnit (1-(1-B)) := (Units.oneSub _ (hb.trans_lt ht)).isUnit
  rw [sub_sub_cancel,isUnit_iff_isUnit_det] at hu
  refine ⟨hu,(le_div_iff₀ (sub_pos.mpr ht)).mpr ?_⟩
  have hi : B⁻¹ = 1 + (1-B)*B⁻¹ := by
    rw [sub_mul,one_mul,mul_nonsing_inv _ hu,add_sub_cancel]
  have he := norm_add_le (1 : Square n) ((1-B)*B⁻¹)
  rw [← hi] at he
  have hp : IsProjection (1 : Square n) := ⟨by simp,by simp⟩
  have hx := (norm_mul_le (1-B) B⁻¹).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  linarith [hp.norm_le_one]

theorem dual_norm {X : Block ℂ m n} (ht : t < 1) (hX : ‖Xᴴ*X-1‖ ≤ t) :
    ‖X * (Xᴴ*X)⁻¹‖^2 ≤ 1/(1-t) := by
  obtain ⟨hu,hb⟩ := inverse_estimate ht hX
  rw [sq,← l2_opNorm_conjTranspose_mul_self,conjTranspose_mul,
    conjTranspose_nonsing_inv,conjTranspose_mul Xᴴ X,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ Xᴴ X,nonsing_inv_mul _ hu,Matrix.one_mul]
  exact hb

theorem normalized_pair {X : Block ℂ m n} {Y : Block ℂ m k}
    (ht : t < 1) (hX : ‖Xᴴ*X-1‖ ≤ t) (hY : ‖Yᴴ*Y-1‖ ≤ t) (h : ‖Xᴴ*Y‖ ≤ t) :
    ‖columnProjection X * columnProjection Y‖ ≤ t/(1-t) := by
  let A := X * (Xᴴ*X)⁻¹
  let B := Y * (Yᴴ*Y)⁻¹
  have he : columnProjection X * columnProjection Y = A * (Xᴴ*Y) * Bᴴ := by
    simp only [A,B,columnProjection,conjTranspose_mul,conjTranspose_nonsing_inv,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hn : ‖A‖ * ‖B‖ ≤ 1/(1-t) := by
    have ha : ‖A‖^2 ≤ 1/(1-t) := dual_norm ht hX
    have hb : ‖B‖^2 ≤ 1/(1-t) := dual_norm ht hY
    nlinarith [sq_nonneg (‖A‖-‖B‖)]
  rw [he]
  calc
    _ ≤ ‖A‖ * ‖Xᴴ*Y‖ * ‖Bᴴ‖ := (l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖A‖ * ‖B‖ * ‖Xᴴ*Y‖ := by rw [l2_opNorm_conjTranspose]; ring
    _ ≤ 1/(1-t) * t := mul_le_mul hn h (norm_nonneg _) (by exact div_nonneg zero_le_one (by linarith))
    _ = _ := by ring

theorem cut_table [Fintype V] (g : Gram F E) (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ P : Table V (above g.psd t), Fits .complex E (t/(1-t)) P ∧
      (∀ v, (P v).rank = g.widths v) ∧ score P = ratio g t := by
  obtain ⟨Y,hY⟩ := cut_factor g.psd ht
  let X := splitColumns g.labels Y
  have he (u v : V) : ‖(X u)ᴴ*X v - block ℂ g.labels u v g.mat‖ ≤ t := by
    have h := (block_norm g.labels u v _).trans hY
    rw [map_sub,block_split] at h
    exact h
  have hi (u : V) : ‖(X u)ᴴ*X u - 1‖ ≤ t := by simpa only [g.identity] using he u u
  have hu (u : V) := (inverse_estimate ht' (hi u)).1
  have hr (u : V) : (columnProjection (X u)).rank = g.widths u := by
    rw [columnProjection_rank _ (hu u),Fintype.card_fin]
  refine ⟨fun v => columnProjection (X v),
    ⟨fun v => columnProjection_proj _ (hu v),fun _ _ _ => trivial,?_⟩,hr,?_⟩
  · intro u v huv
    exact normalized_pair ht' (hi u) (hi v) (by simpa only [g.edges _ _ huv,sub_zero] using he u v)
  · simp only [score,totalRank,hr,size_sum g.labels,ratio]

end BoundaryDomains.Bounds.Spectral
