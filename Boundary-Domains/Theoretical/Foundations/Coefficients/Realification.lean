import Theoretical.Foundations.Tables.Transport

/-! # Realification without changing score or increasing the edge window -/

noncomputable section
namespace BoundaryDomains

open scoped Matrix Matrix.Norms.L2Operator
open Matrix
open RealBlocks

variable {d : ℕ} {V : Type*} {E : V → V → Prop} {z τ : ℝ}

private theorem doubled_mul (X Y : Square d) : doubled (X*Y) = doubled X * doubled Y := by
  have re : rePart (X*Y) = rePart X * rePart Y - imPart X * imPart Y := by
    ext i j
    simp [rePart, imPart, mul_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  have im : imPart (X*Y) = rePart X * imPart Y + imPart X * rePart Y := by
    ext i j
    simp [rePart, imPart, mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
  unfold doubled
  rw [fromBlocks_multiply, re, im, neg_mul, mul_neg, mul_neg, neg_mul]
  simp only [sub_eq_add_neg, neg_add, add_comm]

private theorem doubled_star (X : Square d) : doubled Xᴴ = (doubled X)ᴴ := by
  have re : rePart Xᴴ = (rePart X)ᴴ := by ext i j; simp [rePart]
  have im : imPart Xᴴ = -(imPart X)ᴴ := by ext i j; simp [imPart]
  simp [doubled, re, im, fromBlocks_conjTranspose]

theorem realify_mul (A B : Square d) : realify (A*B) = realify A * realify B := by
  change reindex finSumFinEquiv finSumFinEquiv (doubled (A*B)) = _
  rw [doubled_mul]
  exact (submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _).symm

theorem realify_star (A : Square d) : realify Aᴴ = (realify A)ᴴ := by
  change reindex finSumFinEquiv finSumFinEquiv (doubled Aᴴ) =
    (reindex finSumFinEquiv finSumFinEquiv (doubled A))ᴴ
  rw [doubled_star, conjTranspose_reindex]

theorem realify_rank {P : Square d} (hp : IsProjection P) :
    (realify P).rank = P.rank * 2 := by
  have tr := (map_projection realify realify_mul realify_star hp).trace_eq_rank
  change (reindex finSumFinEquiv finSumFinEquiv (doubled P)).trace = _ at tr
  have re : (rePart P).trace = (P.trace.re : ℂ) := by
    simp [rePart, Matrix.trace, Complex.re_sum]
  rw [reindex_trace] at tr
  have t : (doubled P).trace = (rePart P).trace + (rePart P).trace := by
    simp [doubled, Matrix.trace, Fintype.sum_sum_type]
  rw [t, re, hp.trace_eq_rank, Complex.natCast_re, Complex.ofReal_natCast] at tr
  rw [← two_mul, mul_comm] at tr
  exact_mod_cast tr.symm

theorem Fits.realify {F : Coeff} {P : Table V d} (hp : Fits F E z P) :
    Fits .real E z (fun v => BoundaryDomains.realify (P v)) := by
  apply transport_fits _ realify_mul realify_star _ hp
  intro A _ i j
  change (doubled A (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)).im = 0
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [doubled, rePart, imPart]

theorem Fits.rationalize {P : Table V d} (hp : Fits .gaussian E z P) :
    Fits .rational E z (fun v => BoundaryDomains.realify (P v)) := by
  apply transport_fits _ realify_mul realify_star _ hp
  intro A h i j
  change ∃ q : ℚ, doubled A (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = (q : ℂ)
  rcases finSumFinEquiv.symm i with i|i <;> rcases finSumFinEquiv.symm j with j|j <;>
    obtain ⟨a,b,h'⟩ := h i j
  · exact ⟨a, by simp [doubled, rePart, h']⟩
  · exact ⟨-b, by simp [doubled, imPart, h']⟩
  · exact ⟨b, by simp [doubled, imPart, h']⟩
  · exact ⟨a, by simp [doubled, rePart, h']⟩

variable [Fintype V]

theorem realify_score {F : Coeff} {P : Table V d} (hp : Fits F E z P) :
    score (fun v => realify (P v)) = score P :=
  scaled_score (k := 2) (by decide) _ _ (by omega) fun v => realify_rank (hp.proj v)

theorem Reaches.realify {F : Coeff} (h : Reaches F E z τ d) :
    Reaches .real E z τ (d+d) := by
  obtain ⟨hd,P,hp,ht⟩ := h
  exact ⟨by omega,_,hp.realify,by rw [realify_score hp]; exact ht⟩

theorem real_eq_complex (E : V → V → Prop) (hz : 0 ≤ z) :
    envelope .real E z = envelope .complex E z := by
  refine le_antisymm (envelope_le hz fun _ hd _ hp =>
    (hp.extend (H := .complex) (fun _ _ => trivial)).le_envelope hd) ?_
  refine envelope_le hz fun d hd P hp => ?_
  rw [← realify_score hp]
  exact hp.realify.le_envelope (by omega)

theorem rational_eq_gaussian (E : V → V → Prop) (hz : 0 ≤ z) :
    envelope .rational E z = envelope .gaussian E z := by
  apply le_antisymm
  · refine envelope_le hz fun _ hd _ hp => (hp.extend (H := .gaussian) ?_).le_envelope hd
    rintro _ ⟨a,rfl⟩
    exact ⟨a,0,by simp⟩
  · refine envelope_le hz fun d hd P hp => ?_
    rw [← realify_score hp]
    exact hp.rationalize.le_envelope (by omega)

end BoundaryDomains
