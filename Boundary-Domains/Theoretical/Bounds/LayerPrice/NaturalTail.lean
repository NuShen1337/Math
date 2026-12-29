import Theoretical.Bounds.LayerPrice.NaturalScale
import Theoretical.Bounds.MetricCuts.CompressionTest

/-! # Energy outside the spectral subspace after normalization -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral

theorem natural_bounds (hi : U*Uᴴ = R) (hr : IsProjection R) (hp : 0 < p)
    (hb : Bᴴ*B = 1) (hl : ‖(1-R)*B‖^2 ≤ 1/(1+p)) :
    let W := natural U B
    (Uᴴ*W)ᴴ*(Uᴴ*W) = 1 ∧ (W-U*(Uᴴ*W))ᴴ*(W-U*(Uᴴ*W)) ≤ (1/p) • (1 : Square k) := by
  intro W
  have ht : 1/(1+p) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hg : ‖(Uᴴ*B)ᴴ*(Uᴴ*B)-1‖ ≤ 1/(1+p) := by
    simpa only [hb] using compressed_error hi hr hl hl
  obtain ⟨hu,hn⟩ := inverse_estimate ht hg
  obtain ⟨hz,he⟩ := scale_gram hu hb
  refine ⟨hz,?_⟩
  have hc : Wᴴ*W ≤ (1+1/p:ℝ) • (1 : Square k) := by
    rw [← Algebra.algebraMap_eq_smul_one,
      ← CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity)
        (posSemidef_conjTranspose_mul_self _).nonneg]
    unfold W
    rw [he]
    exact hn.trans (le_of_eq (by rw [div_eq_iff (sub_pos.mpr ht).ne']; field_simp; ring))
  have hv := gram_difference hi hr W W
  have hz' : (Uᴴ*W)ᴴ*(Uᴴ*W) = 1 := hz
  rw [hz'] at hv
  rw [← Matrix.mul_assoc U Uᴴ W,hi,show W-R*W = (1-R)*W by rw [Matrix.sub_mul,Matrix.one_mul]]
  have h : ((1-R)*W)ᴴ*((1-R)*W) = Wᴴ*W-1 := by
    rw [← neg_inj,← hv,neg_sub]
  rw [h,sub_le_iff_le_add]
  rw [add_smul,one_smul,add_comm] at hc
  exact hc

end BoundaryDomains.Bounds.Budget
