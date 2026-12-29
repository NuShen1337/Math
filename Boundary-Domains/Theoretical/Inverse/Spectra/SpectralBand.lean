import Theoretical.Inverse.Spectra.OrderedForm

/-! # Comparing spectral subspaces belonging to different bases -/

noncomputable section
namespace BoundaryDomains.Ordered

open Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {A B P Q R : Square d} {U V : unitary (Square d)} {a b : Fin d → ℝ}

theorem band_projection (U : unitary (Square d)) (S : Finset (Fin d)) :
    IsProjection (band U S) := by
  refine ⟨form_star _ _,?_⟩
  rw [band,← form_mul]
  congr 1
  funext i
  split <;> simp

theorem band_rank (U : unitary (Square d)) (S : Finset (Fin d)) :
    (band U S).rank = S.card := by
  have h := (band_projection U S).trace_eq_rank
  rw [band,form_trace] at h
  simpa [band] using h.symm

theorem upper_band (U : unitary (Square d)) (ha : Monotone a) (i : Fin d) :
    let P := band U (Finset.Iic i)
    P * form U a * P ≤ (a i : ℂ) • P := by
  dsimp only [band]
  rw [← form_mul,← form_mul,← form_smul]
  apply form_mono
  intro j
  split
  · simpa using ha (Finset.mem_Iic.mp ‹_›)
  · simp

theorem lower_band (U : unitary (Square d)) (ha : Monotone a) (i : Fin d) :
    let P := band U (Finset.Ici i)
    (a i : ℂ) • P ≤ P * form U a * P := by
  dsimp only [band]
  rw [← form_mul,← form_mul,← form_smul]
  apply form_mono
  intro j
  split
  · simpa using ha (Finset.mem_Ici.mp ‹_›)
  · simp

theorem common_section (hp : IsProjection P) (hq : IsProjection Q) (hr : d < P.rank + Q.rank) :
    ∃ R : Square d, IsProjection R ∧ 0 < R.rank ∧ P*R = R ∧ Q*R = R := by
  obtain ⟨R,hR,he⟩ := projection_onto (P.mulVecLin.range ⊓ Q.mulVecLin.range)
  refine ⟨R,hR,?_,hp.mul_eq_of_range (he.le.trans inf_le_left),
    hq.mul_eq_of_range (he.le.trans inf_le_right)⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq P.mulVecLin.range Q.mulVecLin.range
  have hu := (P.mulVecLin.range ⊔ Q.mulVecLin.range).finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at hu
  rw [Matrix.rank,he]
  unfold Matrix.rank at hr
  omega

theorem sandwich_section (hp : IsProjection P) (hr : IsProjection R) (h : P*R = R)
    (A : Square d) : R * (P*A*P) * R = R*A*R := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.reverse hr h,Matrix.mul_assoc _ P,h]

theorem scalar_order (hr : IsProjection R) (hpos : 0 < R.rank) {x y : ℝ}
    (h : (x:ℂ) • R ≤ (y:ℂ) • R) : x ≤ y := by
  have ht := (Matrix.le_iff.mp h).trace_nonneg
  rw [trace_sub,trace_smul,trace_smul,hr.trace_eq_rank] at ht
  have he := (Complex.le_def.mp (sub_nonneg.mp ht)).1
  simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    zero_mul,sub_zero] at he
  exact le_of_mul_le_mul_right he (by positivity : (0:ℝ) < R.rank)

/-- Loewner comparison of the sorted lists. The two unitaries are
independent and no joint diagonalization occurs in the proof. -/
theorem sorted_le (ha : Monotone a) (hb : Monotone b) (h : form U a ≤ form V b) (i : Fin d) :
    a i ≤ b i := by
  let P := band U (Finset.Ici i)
  let Q := band V (Finset.Iic i)
  have hp := band_projection U (Finset.Ici i)
  have hq := band_projection V (Finset.Iic i)
  have hk : d < P.rank + Q.rank := by
    unfold P Q
    rw [band_rank,band_rank,Fin.card_Ici,Fin.card_Iic]
    omega
  obtain ⟨R,hr,hpos,h₁,h₂⟩ := common_section hp hq hk
  have hlow := star_left_conjugate_le_conjugate (lower_band U ha i) R
  have hhi := star_left_conjugate_le_conjugate (upper_band V hb i) R
  have hmid := star_left_conjugate_le_conjugate h R
  rw [star_eq_conjTranspose,hr.hermitian] at hmid
  rw [star_eq_conjTranspose,hr.hermitian,sandwich_section hp hr h₁,
    Matrix.mul_smul,hp.reverse hr h₁,Matrix.smul_mul,hr.idem] at hlow
  rw [star_eq_conjTranspose,hr.hermitian,sandwich_section hq hr h₂,
    Matrix.mul_smul,hq.reverse hr h₂,Matrix.smul_mul,hr.idem] at hhi
  exact scalar_order hr hpos (hlow.trans (hmid.trans hhi))

end BoundaryDomains.Ordered
