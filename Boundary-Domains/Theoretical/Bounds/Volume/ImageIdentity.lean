import Theoretical.Bounds.Volume.BlockProjection
import Theoretical.Bounds.Volume.RetainedRange
import Theoretical.Bounds.Weights.GramLower

/-! # The transported block and the full evolving projection have the same range -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem image_identity (h₀ : ∀ i, IsProjection (P i)) (hq : IsPath P Q)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) (hy : Transport Q X Y)
    (i : V) (ht : 0 ≤ t) (hr : (Q t i).rank = (P i).rank)
    (hb : Bᴴ*B = 1) (he : B*Bᴴ = P i) :
    Q t i = columnProjection (Y t * B) := by
  have hk : (Q t i).rank = k := hr.trans (he ▸ (frame_projection hb).2)
  exact onto_columns (hp t ht i) (gram_pos (hy.reciprocal t ht) hb)
    (retains h₀ hq hp hy i ht hb he) hk

theorem corner_inverse (he : M*N = 1) (B : Block ℂ d k) :
    compressed (metric M) B = ((N*B)ᴴ * (N*B))⁻¹ := by
  rw [compressed,reciprocal_gram he,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem corner_trace (J : Square d) (B : Block ℂ d k) :
    ((Bᴴ * B)⁻¹ * (Bᴴ * J * B)).trace = (J * columnProjection B).trace := by
  rw [← Matrix.mul_assoc,trace_mul_comm _ B,columnProjection,trace_mul_comm J]
  simp only [Matrix.mul_assoc]

end BoundaryDomains.Bounds.Flow
