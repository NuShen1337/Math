import Paper.Bounds.Arithmetic.AlgElimination

/-! # Real algebraic tables and their column spectra -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology LogPotential

variable [Fintype V]

theorem alg_ratio (j : AlgFamily E) : ratio j.val 0 ∈ algScores E := by
  let g := j.val
  obtain ⟨Y,hY,hg⟩ := alg_factor g.psd (fun i l => ⟨g.entries i l, j.property i l⟩)
  let X := splitColumns g.labels Y
  have hX (v : V) (i l) : RealAlg (X v i l) := hY _ _
  have h (v u : V) : (X v)ᴴ*X u = block ℂ g.labels v u g.mat :=
    congrArg (block ℂ g.labels v u) hg
  have hi (v : V) : (X v)ᴴ*X v = 1 := (h v v).trans (g.identity v)
  let P : Table V g.mat.rank := fun v => X v*(X v)ᴴ
  have hf (v : V) (i l) : RealAlg (P v i l) :=
    RealAlg.product (A := X v) (B := (X v)ᴴ) (hX v) (fun a b => (hX v b a).conj) i l
  have hm := above_pos g zero_lt_one
  rw [above_zero] at hm
  refine ⟨_,hm,P,⟨fun v => (frame_projection (hi v)).1,fun v i l => (hf v i l).real,?_⟩,hf,?_⟩
  · intro v u hvu
    rw [show P v = X v*(X v)ᴴ by rfl,show P u = X u*(X u)ᴴ by rfl,← cross_control (hi v) (hi u),
      h,g.edges _ _ hvu,norm_zero]
  · have hr : ∀ v, (P v).rank = g.widths v := fun v => (frame_projection (hi v)).2
    simp only [score,totalRank,hr,size_sum g.labels,ratio,above_zero,g]

theorem alg_input {P : Table V d} (hp : Fits .real E 0 P)
    (ha : ∀ v i j, RealAlg (P v i j)) (hpos : 0 < score P) :
    ∃ j : AlgFamily E, score P ≤ ratio j.val 0 := by
  let r := fun v => (P v).rank
  let e : (Σ v, Fin (r v)) ≃ Fin (totalRank P) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin];simp [totalRank,r])
  choose X hx hi he using fun v => alg_frame (hp.proj v) (ha v)
  let Y := columns e X
  let H := Yᴴ*Y
  have hy (i j) : RealAlg (Y i j) := hx _ _ _
  have hh (i j) : RealAlg (H i j) :=
    RealAlg.product (A := Yᴴ) (B := Y) (fun i j => (hy j i).conj) hy i j
  have hn : 0 < totalRank P := by
    by_contra! h
    simp [score,Nat.eq_zero_of_le_zero h] at hpos
  have he' (v u : V) (h : E v u) : block ℂ e v u H = 0 := by
    apply norm_le_zero_iff.mp
    rw [show H = (columns e X)ᴴ * columns e X by rfl,block_columns,cross_control (hi v) (hi u),he,he]
    exact hp.edge _ _ h
  let g : Gram .real E := ⟨_,hn,r,e,H,posSemidef_conjTranspose_mul_self Y,
    fun i j => (hh i j).real,fun v => (block_columns e X v v).trans (hi v),he'⟩
  refine ⟨⟨g,fun i j => (hh i j).integral⟩,?_⟩
  have hm : above g.psd 0 ≤ d := by
    rw [above_zero]
    exact (rank_mul_le_right Yᴴ Y).trans (by simpa using Y.rank_le_card_height)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr (above_pos g zero_lt_one)) (Nat.cast_le.mpr hm)

theorem alg_bounded (E : V → V → Prop) : BddAbove (algScores E) := by
  refine ⟨Fintype.card V,?_⟩
  rintro _ ⟨_,_,P,_,_,rfl⟩
  exact score_le P

theorem alg_unit [Nonempty V] (hL : ∀ v, ¬E v v) :
    ∃ P : Table V 1, Fits .real E 0 P ∧ (∀ v i j, RealAlg (P v i j)) ∧ score P = 1 := by
  obtain ⟨P,hp,he⟩ := trivial_input .rational hL (le_refl 1)
  have hh := fun v i j => RealAlg.rational (hp.coeff v i j)
  exact ⟨P,⟨hp.proj,fun v i j => (hh v i j).real,hp.edge⟩,hh,he⟩

end BoundaryDomains.Bounds.Spectral
