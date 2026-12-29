import Theoretical.Inverse.SignRepair.SpectralSign

/-! # Rounding eigenvalues preserves every exact signed commutation rule -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem sgn_square (a : ℝ) : sgn a * sgn a = 1 := by
  unfold sgn
  split <;> norm_num

theorem sgn_error (a : ℝ) : |a-sgn a| ≤ |a*a-1| := by
  have ht : 1 ≤ |a + sgn a| := by
    unfold sgn
    split
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  rw [show a*a-1 = (a-sgn a)*(a+sgn a) by nlinarith [sgn_square a],abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) ht

theorem sgn_phase {a b : ℝ} (ha : a ≠ 0) (h : (b:ℂ) = phase s * (a:ℂ)) :
    (sgn b:ℂ) = phase s * (sgn a:ℂ) := by
  cases s
  · have hb : b = a := by simpa [phase] using h
    simp [phase,hb]
  · have hb : b = -a := by apply Complex.ofReal_injective;simpa [phase] using h
    rcases lt_or_gt_of_ne ha with hl|hl
    · simp [phase,hb,sgn,hl,show ¬ -a < 0 by linarith]
    · simp [phase,hb,sgn,hl,hl.not_gt]

theorem round_sign [NeZero d] (hc : Cᴴ = C) (hδ : ‖C*C-1‖ ≤ δ) (ht : δ < 1) :
    ∃ B : Square d, Symmetry 1 B ∧ ‖C-B‖ ≤ δ ∧
      ∀ (A : Square d) (s : Bool), A*C = phase s • (C*A) → A*B = phase s • (B*A) := by
  have hh : C.IsHermitian := hc
  let U := hh.eigenvectorUnitary
  let a := hh.eigenvalues
  have he : C = resolve U a := hh.spectral_theorem
  have hs (i : Fin d) : |a i*a i-1| ≤ δ := by
    have hl := hδ
    rw [he,resolve_mul,← resolve_one U,resolve_sub] at hl
    exact (eigen_bounds U _ i).trans hl
  have hn (i : Fin d) : a i ≠ 0 := by
    intro hz
    have h := (hs i).trans_lt ht
    norm_num [hz] at h
  refine ⟨resolve U (fun i => sgn (a i)),sign_of_square (resolve_star _ _) ?_,?_,?_⟩
  · rw [resolve_mul]
    simp only [sgn_square,resolve_one]
  · rw [he,resolve_sub]
    exact resolve_norm U _ ((norm_nonneg _).trans hδ) (fun i => (sgn_error _).trans (hs i))
  · intro A s h
    rw [he,signed_coordinates] at h
    rw [signed_coordinates]
    exact fun i j hij => sgn_phase (hn i) (h i j hij)

end BoundaryDomains.Pauli
