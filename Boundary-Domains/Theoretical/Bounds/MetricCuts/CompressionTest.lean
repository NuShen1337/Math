import Theoretical.Bounds.SpectralBounds.GramNormalize
import Theoretical.Bounds.Compression.Energy

/-! # Coordinate compression and correction of near isometries -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Unitary
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}

theorem gram_difference (hu : U*Uᴴ = R) (hr : IsProjection R)
    (A : Block ℂ d k) (B : Block ℂ d m) :
    (Uᴴ*A)ᴴ*(Uᴴ*B) - Aᴴ*B = -(((1-R)*A)ᴴ*((1-R)*B)) := by
  have hc := complement hr
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc Aᴴ U Uᴴ,hu,conjTranspose_mul,hc.hermitian,
    ← Matrix.mul_assoc _ (1-R) B,Matrix.mul_assoc Aᴴ (1-R) (1-R),hc.idem,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,neg_sub]

theorem compressed_error (hu : U*Uᴴ = R) (hr : IsProjection R)
    {A : Block ℂ d k} {B : Block ℂ d m}
    (ha : ‖(1-R)*A‖^2 ≤ q) (hb : ‖(1-R)*B‖^2 ≤ q) :
    ‖(Uᴴ*A)ᴴ*(Uᴴ*B) - Aᴴ*B‖ ≤ q := by
  rw [gram_difference hu hr,norm_neg]
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  nlinarith [sq_nonneg (‖(1-R)*A‖-‖(1-R)*B‖)]

theorem compressed_table {A : Frames ℂ d r}
    (hu : U*Uᴴ = R) (hr : IsProjection R)
    (ha : Ortho A) (he : ∀ i j, E i j → (A i)ᴴ*A j = 0)
    (hb : ∀ i, ‖(1-R)*A i‖^2 ≤ q) (hq : q < 1) :
    ∃ P : Table V n, Fits .complex E (q/(1-q)) P ∧ ∀ i, (P i).rank = r i := by
  let C := fun i => Uᴴ*A i
  have hi (i) : ‖(C i)ᴴ*C i - 1‖ ≤ q := by
    simpa only [ha i] using compressed_error hu hr (hb i) (hb i)
  have ht i := (inverse_estimate hq (hi i)).1
  refine ⟨fun i => columnProjection (C i),
    ⟨fun i => columnProjection_proj _ (ht i),fun _ _ _ => trivial,?_⟩,fun i => ?_⟩
  · intro i j hij
    apply normalized_pair hq (hi i) (hi j)
    simpa only [he i j hij,sub_zero] using compressed_error hu hr (hb i) (hb j)
  rw [columnProjection_rank _ (ht i),Fintype.card_fin]

end BoundaryDomains.Bounds.Flow
