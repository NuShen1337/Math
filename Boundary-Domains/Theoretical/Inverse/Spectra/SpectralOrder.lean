import Theoretical.Inverse.Spectra.SpectralBand

/-! # Ordered spectral estimates for powers and perturbations -/

noncomputable section
namespace BoundaryDomains.Ordered

open Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {A B P Q R : Square d} {U V : unitary (Square d)} {a b : Fin d → ℝ}

theorem form_real (U : unitary (Square d)) (c : ℝ) (a : Fin d → ℝ) :
    form U (fun i => c * a i) = c • form U a := by
  rw [form_smul]
  ext
  simp [Complex.real_smul]

theorem form_const (U : unitary (Square d)) (c : ℝ) :
    form U (fun _ => c) = c • (1 : Square d) := by
  simpa only [mul_one,form_one] using form_real U c (fun _ => 1)

theorem values_le (ha : A.IsHermitian) (hb : B.IsHermitian) (h : A ≤ B) (i : Fin d) :
    values ha i ≤ values hb i := by
  apply sorted_le (U := ha.eigenvectorUnitary) (V := hb.eigenvectorUnitary)
    (values_mono ha) (values_mono hb) _ i
  rwa [← represent ha,← represent hb]

theorem value_window (ha : 0 ≤ A) (hb : A ≤ 1) (i : Fin d) :
    0 ≤ values ha.posSemidef.isHermitian i ∧ values ha.posSemidef.isHermitian i ≤ 1 := by
  let h := ha.posSemidef.isHermitian
  constructor
  · apply sorted_le (a := fun _ => 0) (U := h.eigenvectorUnitary) (V := h.eigenvectorUnitary)
      monotone_const (values_mono h) _ i
    rw [form_zero,← represent h]
    exact ha
  · apply sorted_le (b := fun _ => 1) (U := h.eigenvectorUnitary) (V := h.eigenvectorUnitary)
      (values_mono h) monotone_const _ i
    rw [← represent h,form_one]
    exact hb

theorem contraction_power (ha : 0 ≤ A) (hb : A ≤ 1) {p q : ℕ} (hq : q ≤ p) :
    A^p ≤ A^q := by
  let h := ha.posSemidef.isHermitian
  have ht (i : Fin d) : values h i ^ p ≤ values h i ^ q :=
    pow_le_pow_of_le_one (value_window ha hb i).1 (value_window ha hb i).2 hq
  have he := form_mono h.eigenvectorUnitary ht
  rwa [form_pow,form_pow,← represent h] at he

theorem contraction_sandwich (hr : 0 ≤ R) (hr' : R ≤ 1) (hp : 0 ≤ P) (hp' : P ≤ 1) (k : ℕ) :
    0 ≤ R^k * P * R^k ∧ R^k * P * R^k ≤ R^k := by
  have he : star (R^k) = R^k := (hr.posSemidef.isHermitian.pow k).eq
  have hlow := star_left_conjugate_nonneg hp (R^k)
  have hhi := star_left_conjugate_le_conjugate hp' (R^k)
  rw [he] at hlow hhi
  rw [Matrix.mul_one,← pow_add] at hhi
  exact ⟨hlow,hhi.trans (contraction_power hr hr' (Nat.le_add_right _ _))⟩

theorem shift_le (ha : A.IsHermitian) (hb : B.IsHermitian) {t : ℝ}
    (h : A ≤ B + t • (1 : Square d)) (i : Fin d) :
    values ha i ≤ values hb i + t := by
  apply sorted_le (U := ha.eigenvectorUnitary) (V := hb.eigenvectorUnitary)
    (values_mono ha) (show Monotone (fun i => values hb i + t) from fun _ _ hi => add_le_add_left (values_mono hb hi) _) _ i
  rwa [form_add,form_const,← represent ha,← represent hb]

end BoundaryDomains.Ordered
