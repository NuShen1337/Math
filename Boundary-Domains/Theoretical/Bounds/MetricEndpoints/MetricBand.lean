import Theoretical.Bounds.Observation.MotionBounds
import Theoretical.Bounds.MetricCuts.ColumnCut
import Theoretical.Bounds.MetricCuts.MetricGrowth

/-! # Ambient and column metrics on the same exponential interval -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}
variable {V : Type} [Fintype V] {P : Table V d} {Q : ℝ → Table V d}
variable {X Y : ℝ → Square d} {t T : ℝ}

open Forms

theorem reciprocal_band (h : M.PosDef) {a : ℝ} (ha : 0 < a) :
    1 ≤ M ∧ M ≤ a • (1 : Square d) ↔
      a⁻¹ • (1 : Square d) ≤ M⁻¹ ∧ M⁻¹ ≤ 1 := by
  conv_lhs => rw [resolve_original h]
  rw [resolve_reciprocal h,← resolve_one h.isHermitian.eigenvectorUnitary,
    resolve_scale,resolve_scale,resolved_le,resolved_le,resolved_le,resolved_le]
  have hf (i : Fin d) := h.eigenvalues_pos i
  simp only [mul_one]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun i => (inv_le_inv₀ ha (hf i)).mpr (h₂ i),fun i =>
      (inv_le_one₀ (hf i)).mpr (h₁ i)⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨fun i => (inv_le_one₀ (hf i)).mp (h₂ i),fun i =>
    (inv_le_inv₀ ha (hf i)).mp (h₁ i)⟩

theorem compressed_band (h : M.PosDef) {a : ℝ} (ha : 0 < a) (hl : 1 ≤ M)
    (hu : M ≤ a • (1 : Square d)) {B : Block ℂ d n} (hb : Bᴴ*B = 1) :
    1 ≤ compressed M B ∧ compressed M B ≤ a • (1 : Square n) := by
  obtain ⟨hx,hy⟩ := (reciprocal_band h ha).mp ⟨hl,hu⟩
  apply (reciprocal_band (positive_metric_block h hb) ha).mpr
  rw [inverse_compression h hb]
  constructor
  · simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hb] using compress_le hx B
  · simpa only [Matrix.mul_one,hb] using compress_le hy B

theorem exponential_band (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hy : Transport Q X Y) (ht : 0 ≤ T) :
    let a := Real.exp (Fintype.card V*T)
    (1 ≤ metric (X T) ∧ metric (X T) ≤ a • (1 : Square d)) ∧
    ∀ n (B : Block ℂ d n), Bᴴ*B = 1 →
      1 ≤ compressed (metric (X T)) B ∧
      compressed (metric (X T)) B ≤ a • (1 : Square n) := by
  have h := metric_pos (hy.reciprocal T ht)
  have hl := above_identity hq hp hy ht
  have hu : metric (X T) ≤ Real.exp (Fintype.card V*T) • (1 : Square d) := by
    rw [resolve_original h,← resolve_one h.isHermitian.eigenvectorUnitary,
      resolve_scale,resolved_le]
    intro i
    rw [mul_one]
    exact (Real.log_le_iff_le_exp (h.eigenvalues_pos i)).mp (log_ceiling hy hp ht i)
  exact ⟨⟨hl,hu⟩,fun _ _ hb => compressed_band h (Real.exp_pos _) hl hu hb⟩

end BoundaryDomains.Bounds.Flow
