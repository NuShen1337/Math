import Theoretical.Inverse.Estimates.ColumnBudget

/-! # One unitary for the entire column and all three estimates -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Finset Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical MatrixOrder

variable {d m n p q : ℕ} {z δ L M : ℝ} {g : Kind} {X Y : Block ℂ m n}

open Forms

/-- Volume II, Lemma 17.1. The choice of J precedes the choice of the error measure. -/
theorem whole_column {V : Fin 11 → Square n} (hv : ∑ a, (V a)ᴴ*V a = 1)
    (i : Fin 11) {S : Finset (Fin 11)} (hs : S.Nonempty) (U : Fin 11 → Frame n) :
    ∃ J : Frame n, ∀ (g : Kind) (z δ L : ℝ), 0 ≤ δ → 0 ≤ z → 0 ≤ L →
      (∀ a, Estimate g n z δ L (V a - if a ∈ S then (U a).val * V i else 0)) →
      ∀ a ∈ S, Estimate g n z δ (23*L)
        (V a - ((Real.sqrt S.card:ℝ):ℂ)⁻¹ • ((U a).val * J.val)) := by
  let b := ((Real.sqrt S.card:ℝ):ℂ)
  obtain ⟨J,hJ⟩ := polar (b • V i)
  refine ⟨J,?_⟩
  intro g z δ L hδ hz hL h a ha
  have hh := hJ g n z δ (22*L) (column_cost hv i h hδ hz hL)
  have hc : (1:ℝ) ≤ Real.sqrt S.card := by
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast Finset.card_pos.mpr hs
  have hn : ‖b⁻¹‖ ≤ 1 := by
    unfold b
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ hc
  have hb : b ≠ 0 := by
    unfold b
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hc).ne'
  have he := hh.scale b⁻¹ hδ hz (by positivity)
  rw [max_eq_left hn,one_mul,smul_sub,inv_smul_smul₀ hb] at he
  have ht := h a
  rw [ite_eq_left ha] at ht
  have hu := ht.add (he.mul_left (unitary_bound (U a))) hδ hL (by positivity)
  rwa [Matrix.mul_sub,Matrix.mul_smul,sub_add_sub_cancel,show L + 22*L = 23*L by ring] at hu

end BoundaryDomains.Gauge
