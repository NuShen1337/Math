import Theoretical.Bounds.AlgebraicFrames.FrameScalars

/-! # Algebraic entries over the real and complex fields -/

noncomputable section
namespace BoundaryDomains.Bounds.AlgFrame

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {K : Type} [RCLike K] {m d : ℕ} {r : V → ℕ}

open RCLike

def entry (n : ℕ) (x : K) : K :=
  (atIndex n (re x) : K) + (atIndex n (im x) : K) * I

theorem alg_I : IsAlgebraic ℚ (I : K) := by
  rcases (I_mul_I (K := K)) with h|h
  · rw [h]; exact isAlgebraic_zero
  exact IsAlgebraic.of_pow (n := 2) (by decide)
    (by rw [pow_two,h]; exact isAlgebraic_one.neg)

theorem alg_coe {x : ℝ} : IsAlgebraic ℚ (x : K) ↔ IsAlgebraic ℚ x := by
  let f : ℝ →ₐ[ℚ] K := RCLike.ofRealAm.restrictScalars ℚ
  exact isAlgebraic_algHom_iff f f.injective

theorem alg_parts {x : K} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (re x) ∧ IsAlgebraic ℚ (im x) := by
  have hc : IsAlgebraic ℚ (starRingEnd K x) :=
    IsAlgebraic.algHom ((RCLike.conjAe.restrictScalars ℚ).toAlgHom) hx
  have hh : IsAlgebraic ℚ ((1:K)/2) := by
    simpa using (isAlgebraic_algebraMap (A := K) ((1:ℚ)/2))
  rw [← alg_coe (K := K),← alg_coe (K := K) (x := im x),re_eq_add_conj,im_eq_conj_sub]
  simpa only [div_eq_mul_inv,one_mul] using
    And.intro ((hx.add hc).mul hh) ((alg_I.mul (hc.sub hx)).mul hh)

theorem alg_entry (n : ℕ) (x : K) : IsAlgebraic ℚ (entry n x) :=
  ((alg_coe (K := K)).mpr (algebraic _ _)).add
    (((alg_coe (K := K)).mpr (algebraic _ _)).mul alg_I)

theorem fixed_entry {x : K} (hx : IsAlgebraic ℚ x) :
    ∀ᶠ n in atTop, entry n x = x := by
  obtain ⟨hr,hi⟩ := alg_parts hx
  filter_upwards [fixed hr,fixed hi] with n hn hk
  rw [entry,hn,hk,re_add_im]

theorem parts (x : K) :
    ∀ᶠ n in atTop, re (entry n x) = atIndex n (re x) ∧ im (entry n x) = atIndex n (im x) := by
  filter_upwards [fixed (x := 0) isAlgebraic_zero] with n h
  simp only [entry,map_add,ofReal_re,ofReal_im,re_ofReal_mul,im_ofReal_mul,I_re,
    mul_zero,add_zero,zero_add,true_and]
  rcases I_eq_zero_or_im_I_eq_one (K := K) with hi|hi
  · rw [im_eq_zero hi,h,zero_mul]
  rw [hi,mul_one]

end BoundaryDomains.Bounds.AlgFrame
