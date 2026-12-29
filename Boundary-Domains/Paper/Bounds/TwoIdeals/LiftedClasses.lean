import Paper.Bounds.TwoIdeals.TraceClosure
import Paper.Inverse.TraceAlgebra.TraceRoundingLemmas

/-! # Rounding a class modulo trace error at arbitrary physical orders -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}
variable {A B : Family D}

theorem reverse_error (ha : TraceNull (A-B)) : TraceNull (B-A) := by
  unfold TraceNull at *
  refine ha.congr fun i => ?_
  change hsSquare (A.val i-B.val i) = hsSquare (B.val i-A.val i)
  rw [← neg_sub (A.val i) (B.val i)]
  rw [hsSquare,hsSquare,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

theorem compose_error {C : Family D} (ha : TraceNull (A-B)) (hb : TraceNull (B-C)) :
    TraceNull (A-C) := by
  simpa only [sub_add_sub_cancel] using ha.add hb

theorem product_error {C H : Family D} (ha : TraceNull (A-B)) (hb : TraceNull (C-H)) :
    TraceNull (A*C-B*H) := by
  simpa only [sub_mul,mul_sub,sub_add_sub_cancel] using (ha.right C).add (hb.left B)

theorem lift_class (ha : TraceNull (star A-A)) (hi : TraceNull (A*A-A)) :
    ∃ P : Family D, TraceNull (A-P) ∧ ∀ i, IsProjection (P.val i) := by
  let H := (2:ℂ)⁻¹ • (A + star A)
  have he : TraceNull (H-A) := by
    have h := ha.left (algebraMap ℂ (Family D) (2:ℂ)⁻¹)
    rw [← Algebra.smul_def] at h
    have hy : H-A = (2:ℂ)⁻¹ • (star A-A) := by
      calc
        _ = (2:ℂ)⁻¹ • ((A + star A) - (2:ℂ) • A) := by
          rw [smul_sub,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
        _ = _ := by rw [two_smul,add_sub_add_left_eq_sub]
    rwa [hy]
  have hh (i) : (H.val i)ᴴ = H.val i := by
    change ((2:ℂ)⁻¹ • (A.val i + (A.val i)ᴴ))ᴴ = (2:ℂ)⁻¹ • (A.val i + (A.val i)ᴴ)
    rw [conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
    simp
  have hx := compose_error (compose_error (product_error he he) hi) (reverse_error he)
  choose P hp hv using fun i => Tracial.round_selfadjoint (hh i)
  let B : Family D := ⟨P,1,fun i => (hp i).norm_le_one⟩
  refine ⟨B,compose_error (reverse_error he) ?_,hp⟩
  unfold TraceNull at hx ⊢
  have ht := hx.const_mul 4
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => hs_nonneg _) hv

end BoundaryDomains.Bounds.TwoIdeals
