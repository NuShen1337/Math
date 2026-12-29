import Statement.Inverse.Programs.RoundData
import Theoretical.Foundations.HermitianForms.DiagonalMetric

/-! # Spectral coordinates for positive contractions -/

noncomputable section
namespace BoundaryDomains.Rounding

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {A B C D E : Square d} {x y t u : ℝ}

open Forms

theorem effect_spectrum (h : Effect A) :
    ∃ (U : Frame d) (x : Fin d → ℝ), A = resolve U x ∧
      ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  let U : Frame d := h.1.1.eigenvectorUnitary
  let x := h.1.1.eigenvalues
  have he : A = resolve U x := h.1.1.spectral_theorem
  refine ⟨U,x,he,fun i => ⟨h.1.eigenvalues_nonneg i,?_⟩⟩
  have hc := h.2.conjTranspose_mul_mul_same (U : Square d)
  rw [he,resolve,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,frame_cancel,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,frame_cancel,Matrix.one_mul,
    Matrix.mul_assoc,frame_cancel,Matrix.mul_one] at hc
  have hi := (Complex.nonneg_iff.mp (hc.diag_nonneg (i := i))).1
  simpa using hi

theorem trace_rank (h : Effect A) : A.trace.re ≤ A.rank := by
  obtain ⟨U,x,rfl,hx⟩ := effect_spectrum h
  rw [resolve_trace,resolve_rank,← sum_boole]
  refine sum_le_sum fun i _ => ?_
  split
  · exact (hx i).2
  · next hn => simp [not_ne_iff.mp hn]

theorem effect_rotate (U : Frame d) (h : Effect A) :
    Effect ((U : Square d)*A*(U : Square d)ᴴ) := by
  refine ⟨h.1.mul_mul_conjTranspose_same _,?_⟩
  have hc := h.2.mul_mul_conjTranspose_same (U : Square d)
  rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,frame_back] at hc

theorem rotate_rank (U : Frame d) (A : Square d) :
    ((U : Square d)*A*(U : Square d)ᴴ).rank = A.rank := by
  have hu : IsUnit (U : Square d) := ⟨⟨U.val,U.valᴴ,frame_back U,frame_cancel U⟩,rfl⟩
  rw [rank_mul_eq_left_of_isUnit_det _ _
      ((isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_conjTranspose _).mpr hu)),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hu)]

theorem five_lower (ha : 0 ≤ A.trace.re) (Y : Fin 5 → Square d) (hy : ∀ i, Effect (Y i))
    (ht : ∑ i, Y i = 1+1+A) : 2*d+⌈A.trace.re⌉₊ ≤ ∑ i, (Y i).rank := by
  have h := sum_le_sum (s := univ) fun i _ => trace_rank (hy i)
  rw [← Complex.re_sum,← trace_sum,ht,trace_add,trace_add,trace_one,Fintype.card_fin,
    Complex.add_re,Complex.add_re,Complex.natCast_re,← Nat.cast_sum] at h
  rw [add_comm,← Nat.ceil_add_natCast ha,Nat.ceil_le]
  push_cast at h ⊢
  linarith

end BoundaryDomains.Rounding
