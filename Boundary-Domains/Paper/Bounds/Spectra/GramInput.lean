import Paper.Bounds.Arithmetic.MaskCorrection
import Theoretical.Bounds.SpectralBounds.GramNormalize
import Theoretical.Foundations.Coefficients.Density

/-! # Converting a single table over its own field -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

variable [Fintype V] {Δ : ℕ} {P : Table V d}

theorem input_witness (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (hb : ∀ u, degree E u ≤ Δ) (hw : 0 ≤ w) (hf : F.admits (((Δ:ℝ)*w:ℝ):ℂ))
    (hp : Fits F E w P) (hpos : 0 < score P) (ht : (1+(Δ:ℝ)*w)⁻¹ * (2*(Δ:ℝ)*w) ≤ t) (ht' : t < 1) :
    ∃ g : Gram F E, above g.psd t ≤ d*Factor.copies F ∧ score P ≤ ratio g t := by
  obtain ⟨e,A,hh,ha,hr,hi,he,hn,hc⟩ := frame_input hp hpos
  obtain ⟨h',he'⟩ := clean_high e hs hb hh hw ht he
  let g : Gram F E := ⟨_,hn,_,e,_,h',clean_field _ _ ha hf,
    clean_diagonal hL hi (by positivity),fun _ _ huv => clean_edges hL e _ _ huv⟩
  have hj : above g.psd t ≤ d*Factor.copies F := he'.trans hr
  refine ⟨g,hj,?_⟩
  rw [hc]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (above_pos g ht'))
    (Nat.cast_le.mpr hj)

theorem trivial_input [Nonempty V] (F : Coeff) (hL : ∀ v, ¬E v v) (hd : 0 < d) :
    ∃ P : Table V d, Fits F E 0 P ∧ score P = 1 := by
  let v : V := Classical.arbitrary _
  let P : Table V d := fun u => if u = v then 1 else 0
  refine ⟨P,⟨?_,?_,?_⟩,?_⟩
  · intro u
    unfold P
    split <;> [exact projection_one _;exact projection_zero _]
  · intro u i j
    unfold P
    split <;> [exact admits_one_matrix _ _ _;exact F.zero]
  · intro a b hab
    by_cases h : a = v
    · subst a
      have h' : b ≠ v := fun hb => hL _ (hb ▸ hab)
      simp [P,h']
    · simp [P,h]
  · have he : totalRank P = d := by
      rw [totalRank,Finset.sum_eq_single v]
      · simp [P]
      · intro u _ hu
        simp [P,hu]
      · simp
    rw [score,he,div_self (Nat.cast_ne_zero.mpr hd.ne')]

theorem positive_optimizer [Nonempty V] (F : Coeff) (hL : ∀ v, ¬E v v) (hd : 0 < d)
    (hw : 0 ≤ w) :
    ∃ P : Table V d, Fits F E w P ∧ score P = optimum F E d w ∧ 0 < score P := by
  obtain ⟨Q,hq,he⟩ := trivial_input F hL hd
  obtain ⟨P,hp,hv⟩ := optimum_attained F E d hw
  exact ⟨P,hp,hv,hv.symm ▸ (show 0 < optimum F E d w from
    lt_of_lt_of_le (he.symm ▸ zero_lt_one) (hq.widen hw).le_optimum)⟩

theorem degree_upper (E : V → V → Prop) (v : V) : degree E v ≤ Fintype.card V :=
  Finset.card_le_univ _

theorem strict_input (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (hp : Fits F E 0 P) (hpos : 0 < score P) :
    ∃ g : Gram F E, above g.psd 0 ≤ d*Factor.copies F ∧ score P ≤ ratio g 0 :=
  input_witness hs hL (degree_upper E) le_rfl (by simp [F.zero]) hp hpos
    (by simp) zero_lt_one

end BoundaryDomains.Bounds.Spectral
