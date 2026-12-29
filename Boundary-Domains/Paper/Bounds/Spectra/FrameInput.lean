import Paper.Bounds.Spectra.GramBase

/-! # Frame coordinates of a projection table with a small edge window -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem cross_control {X : Block ℂ m d} {Y : Block ℂ m k}
    (hx : Xᴴ*X = 1) (hy : Yᴴ*Y = 1) :
    ‖Xᴴ*Y‖ = ‖(X*Xᴴ)*(Y*Yᴴ)‖ := by
  have ht {a b c l : ℕ} {M : Block ℂ a b} {N : Block ℂ b c} {L : Block ℂ c l}
      (hm : ‖M‖ ≤ 1) (hl : ‖L‖ ≤ 1) : ‖M*N*L‖ ≤ ‖N‖ := by
    refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hl).trans ?_)
    exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hm)
  have hhx := frame_contraction hx
  have hhy := frame_contraction hy
  apply le_antisymm
  · have h := ht (M := Xᴴ) (N := (X*Xᴴ)*(Y*Yᴴ)) (L := Y)
      (by rw [l2_opNorm_conjTranspose];exact hhx) hhy
    rwa [← Matrix.mul_assoc Xᴴ (X*Xᴴ),← Matrix.mul_assoc Xᴴ X,hx,Matrix.one_mul,
      Matrix.mul_assoc Xᴴ,Matrix.mul_assoc Y,hy,Matrix.mul_one] at h
  · have h := ht (M := X) (N := Xᴴ*Y) (L := Yᴴ) hhx
      (by rw [l2_opNorm_conjTranspose];exact hhy)
    simpa only [Matrix.mul_assoc] using h

variable [Fintype V] {P : Table V d}

theorem frame_input (hp : Fits F E w P) (hpos : 0 < score P) :
    let k := Factor.copies F
    let n := totalRank P*k
    let r := fun v => (P v).rank*k
    ∃ (e : (Σ v, Fin (r v)) ≃ Fin n) (A : Square n),
      A.PosSemidef ∧ (∀ i j, F.admits (A i j)) ∧ A.rank ≤ d*k ∧
      (∀ v, block ℂ e v v A = 1) ∧ (∀ v u, E v u → ‖block ℂ e v u A‖ ≤ w) ∧
      0 < n ∧ score P = (n:ℝ)/(d*k:ℕ) := by
  let k := Factor.copies F
  let n := totalRank P*k
  let r := fun v => (P v).rank*k
  let e : (Σ v, Fin (r v)) ≃ Fin n := Fintype.equivOfCardEq (by simp [r,n,totalRank,Finset.sum_mul])
  have hx (v : V) := amplified_basis (hp.proj v) (hp.coeff v)
  choose X hf hi he using hx
  let Y := columns e X
  have hy (i j) : F.admits (Y i j) := hf _ _ _
  have hk := copies_pos F
  refine ⟨e,Yᴴ*Y,posSemidef_conjTranspose_mul_self _,Coeff.product
    (fun i j => Coeff.conj (hy j i)) hy,?_,?_,?_,?_,?_⟩
  · exact (rank_mul_le_right _ _).trans (by simpa using Y.rank_le_card_height)
  · intro v
    rw [show Y = columns e X by rfl,block_columns]
    exact hi v
  · intro v u h
    rw [show Y = columns e X by rfl,block_columns,cross_control (hi v) (hi u),he,he]
    exact (hp.amplified k).edge _ _ h
  · have hr : 0 < totalRank P := by
      by_contra! hh
      simp [score,Nat.eq_zero_of_le_zero hh] at hpos
    exact Nat.mul_pos hr hk
  · rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hk.ne')];rfl

end BoundaryDomains.Bounds.Spectral
