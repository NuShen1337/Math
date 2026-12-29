import Theoretical.Inverse.Forms.CommonGram
import Theoretical.Inverse.Programs.ProgramEval
import Theoretical.Foundations.Costs.OptimalCut
import Theoretical.Foundations.Tables.DirectSum

/-! # Exact counts of singular values on a physical direct sum

The lower bound uses a left inverse only on the directions above the
cutoff. Its norm has strict slack even if the cutoff is a singular value.
-/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
variable {V : Type*} {d m k : ℕ} {F : Coeff}
variable {z : ℝ}

theorem pair_rank (A : Square d) (B : Square m) :
    (diagonalPair (A,B)).rank = A.rank + B.rank := by
  obtain ⟨P,D,hp,_,_,h₁,h₂,h₃⟩ := Factor.range_matrix (F:=.complex) (A:=A) (fun _ _ => trivial)
  obtain ⟨Q,C,hq,_,_,h₄,h₅,h₆⟩ := Factor.range_matrix (F:=.complex) (A:=B) (fun _ _ => trivial)
  have h : diagonalPair (P,Q) * diagonalPair (A,B) = diagonalPair (A,B) := by
    rw [← map_mul]
    exact congrArg diagonalPair (Prod.ext h₁ h₄)
  have g : diagonalPair (A,B) * diagonalPair (D,C) = diagonalPair (P,Q) := by
    rw [← map_mul]
    exact congrArg diagonalPair (Prod.ext h₂ h₅)
  rw [← h₃,← h₆,← diagonalPair_rank hp hq]
  exact le_antisymm ((congrArg Matrix.rank h.symm).trans_le (rank_mul_le_left _ _))
    ((congrArg Matrix.rank g.symm).trans_le (rank_mul_le_left _ _))

theorem witness_high (A : Square d) (hz : 0 ≤ z) :
    ∃ L R : Square d, ‖L‖*z < 1 ∧ ‖R‖ ≤ 1 ∧
      IsProjection (L*(A*R)) ∧ (L*(A*R)).rank = badCount A z := by
  obtain ⟨U,hu⟩ := diagonalized A
  obtain ⟨L,hl,hp,hr⟩ := threshold_inverse _ _ hu hz
  exact ⟨L,U.val,hl,frame_contraction U.property.1,hp,hr⟩

theorem high_bound {L R A : Square d} (hz : 0 ≤ z)
    (hl : ‖L‖*z < 1) (hr : ‖R‖ ≤ 1) (hp : IsProjection (L*(A*R))) :
    (L*(A*R)).rank ≤ badCount A z := by
  obtain ⟨B,hb,he⟩ := (best_correction A hz).1
  have hh : ‖L * (A * R) - L * (B * R)‖ < 1 := by
    rw [← Matrix.mul_sub,← Matrix.sub_mul]
    exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hr).trans hb)) (norm_nonneg _)).trans_lt hl)
  rw [← he]
  exact (hp.rank_of_close hh).trans ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))

theorem pair_count (A : Square d) (B : Square m) (hz : 0 ≤ z) :
    badCount (diagonalPair (A,B)) z = badCount A z + badCount B z := by
  apply le_antisymm
  · obtain ⟨X,hx,hX⟩ := (best_correction A hz).1
    obtain ⟨Y,hy,hY⟩ := (best_correction B hz).1
    rw [← hX,← hY,← pair_rank]
    apply badCount_le_rank
    rw [← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le diagonalPair _).trans (max_le hx hy)
  obtain ⟨L,R,hl,hr,hp,he⟩ := witness_high A hz
  obtain ⟨M,T,hm,ht,hq,hf⟩ := witness_high B hz
  have h₁ : ‖diagonalPair (L,M)‖*z < 1 := by
    apply (mul_le_mul_of_nonneg_right
      (NonUnitalStarAlgHom.norm_apply_le diagonalPair _) hz).trans_lt
    rw [Prod.norm_def,max_mul_of_nonneg _ _ hz]
    exact max_lt hl hm
  have h₂ : ‖diagonalPair (R,T)‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le diagonalPair _).trans (max_le hr ht)
  rw [← he,← hf,← diagonalPair_rank hp hq]
  have heq : diagonalPair (L,M) * (diagonalPair (A,B) * diagonalPair (R,T)) =
      diagonalPair (L*(A*R),M*(B*T)) := by rw [← map_mul,← map_mul]; rfl
  rw [← heq]
  exact high_bound hz h₁ h₂ (by rw [heq]; exact diagonalPair_proj hp hq)

theorem repeated_count (A : Square d) (k : ℕ) (hz : 0 ≤ z) :
    badCount (amplify k A) z = badCount A z * k := by
  have hc := contractive _ (amplify_mul (d:=d) k) (amplify_star k)
  apply le_antisymm
  · obtain ⟨B,hb,he⟩ := (best_correction A hz).1
    rw [← he,← Factor.repeat_rank,Factor.repeat_eq]
    exact badCount_le_rank (by rw [← map_sub]; exact (hc _).trans hb)
  obtain ⟨L,R,hl,hr,hp,he⟩ := witness_high A hz
  rw [← he,← amplify_rank k hp,amplify_mul,amplify_mul]
  exact high_bound hz ((mul_le_mul_of_nonneg_right (hc L) hz).trans_lt hl) ((hc R).trans hr)
    (by rw [← amplify_mul,← amplify_mul]; exact map_projection _ (amplify_mul k) (amplify_star k) hp)

end BoundaryDomains.Program
