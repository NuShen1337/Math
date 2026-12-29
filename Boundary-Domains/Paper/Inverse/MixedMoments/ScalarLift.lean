import Paper.Inverse.TraceAlgebra.TraceClass
import Paper.Inverse.TraceAlgebra.ProductLifts
import Theoretical.Inverse.MixedMoments.MixedWriter

/-! # Passing a matrix identity on a filter-large set to the tracial quotient -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Forms Tracial Program Filter Topology

open scoped Matrix Matrix.Norms.L2Operator

variable {N : ℕ} {t ε : ℚ}

theorem map_residual {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [Ring S] [StarRing S] [Algebra ℂ S] (φ : R →ₐ[ℂ] S)
    (hs : ∀ X, φ (star X) = star (φ X)) (H W V : R) :
    φ (residual N t ε H W V) = residual N t ε (φ H) (φ W) (φ V) := by
  simp only [residual,orbit,map_sub,map_smul,map_one,map_add,hs,map_sum,map_mul,map_pow]

theorem residual_at (A W V : SeqMat) (n : ℕ) :
    (residual N t ε A W V).val n = residual N t ε (A.val n) (W.val n) (V.val n) := by
  let φ : SeqMat →ₐ[ℂ] Square n :=
    { toFun := fun X => X.val n
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact map_residual φ (fun _ => rfl) A W V

theorem quotient_residual {ω : Filter ℕ} (A W V : SeqMat)
    (h : ∀ᶠ n in ω, residual N t ε (A.val n) (W.val n) (V.val n) = 0) :
    residual N t ε (quotient ω A) (quotient ω W) (quotient ω V) = 0 := by
  rw [← map_residual (quotient ω) (fun Z => (quotient_star Z).symm),quotient_zero]
  unfold null
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with n hn
  simp [residual_at,hn,hsSquare]

theorem unitary_seqs (W : ∀ n, Frame n) :
    ∃ U : SeqMat, (∀ n, U.val n = (W n).val) ∧
      ∀ ω : Filter ℕ, quotient ω U ∈ unitary (Product ω) := by
  let U : SeqMat := ⟨fun n => (W n).val,1,fun n => frame_contraction (W n).property.1⟩
  exact ⟨U,fun _ => rfl,fun ω => unitary_image ω (fun n => (W n).property)⟩

end BoundaryDomains.Moment
