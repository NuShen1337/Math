import Paper.Inverse.TraceAlgebra.Signs

/-! # A finite family averaging every trace-zero matrix to zero -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

open Unitary
variable {d : ℕ}

theorem sum_zero [NeZero d] {A : Square d} (ha : A.trace = 0) :
    ∃ U : Fin d × (Fin d → Bool) → unitary (Square d),
      ∑ p, (U p).val * A * star (U p).val = 0 := by
  choose W hw using fun k : Fin d => Ordered.permute (Equiv.addRight k) A
  let U (p : Fin d × (Fin d → Bool)) : unitary (Square d) :=
    ⟨signMatrix p.2,sign_unitary _⟩ * W p.1
  have hu (k : Fin d) (s : Fin d → Bool) :
      (U (k,s)).val * A * star (U (k,s)).val =
        signMatrix s * A.submatrix (Equiv.addRight k) (Equiv.addRight k) * star (signMatrix s) := by
    change signMatrix s * (W k).val * A * star (signMatrix s * (W k).val) = _
    rw [hw,star_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨U,?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hu,sign_average]
  ext i j
  rw [Matrix.sum_apply,Matrix.zero_apply]
  by_cases h : i = j
  · subst j
    have he : ∑ k : Fin d, A (Equiv.addRight k i) (Equiv.addRight k i) = 0 := by
      exact (Equiv.sum_comp (Equiv.addLeft i) (fun k => A k k)).trans ha
    simp only [diagonal_apply_eq,submatrix_apply,
      nsmul_eq_mul,← Finset.mul_sum,he,mul_zero]
  · simp only [diagonal_apply_ne _ h,Finset.sum_const_zero]

theorem exists_negative {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Square d) (B : ι → Square d) (hb : ∑ i, B i = 0) :
    ∃ i, (Aᴴ*B i).trace.re ≤ 0 := by
  by_contra! h
  have hp := Finset.sum_pos (s:=Finset.univ) (fun i _ => h i) Finset.univ_nonempty
  rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,hb,Matrix.mul_zero,trace_zero,
    Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem hs_displacement (A B : Square d) (h : (Aᴴ*B).trace.re ≤ 0) :
    hsSquare A ≤ hsSquare (A-B) := by
  have he : (Bᴴ*A).trace.re = (Aᴴ*B).trace.re := by
    have hc := trace_conjTranspose (Aᴴ*B)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at hc
    rw [hc]
    rfl
  have hn := badCount_trace B 0
  simp only [zero_pow (by decide : 2≠0),mul_zero] at hn
  rw [hsSquare,hsSquare,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,trace_sub,trace_sub,trace_sub,Complex.sub_re,
    Complex.sub_re,Complex.sub_re,he]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem traceless_witness [NeZero d] {A : Square d} (ha : A.trace = 0) :
    ∃ U : unitary (Square d), hsSquare A ≤ hsSquare (A*U.val-U.val*A) := by
  obtain ⟨W,hw⟩ := sum_zero ha
  obtain ⟨i,hi⟩ := exists_negative A (fun i => (W i).val*A*star (W i).val) hw
  refine ⟨W i,(hs_displacement _ _ hi).trans ?_⟩
  have he : A - (W i).val*A*star (W i).val =
      (A*(W i).val - (W i).val*A)*star (W i).val := by
    rw [Matrix.sub_mul,Matrix.mul_assoc A (W i).val,(W i).property.2,Matrix.mul_one]
  rw [he]
  exact hs_right_le (by rw [norm_star]; exact frame_contraction (W i).property.1)

end BoundaryDomains.Tracial
