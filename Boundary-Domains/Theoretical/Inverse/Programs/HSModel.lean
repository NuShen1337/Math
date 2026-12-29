import Theoretical.Inverse.Programs.FixedProgram
import Theoretical.Inverse.Programs.TraceThreshold

/-! # Vanishing threshold cost and Hilbert–Schmidt models -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {V J : Type*} {d : ℕ} {F : Coeff} {L : J → Expr V}
  {t s : ℝ} {X : Table V d}

theorem HSModel.norm_limit (M : HSModel F L) (j : J) :
    Tendsto (fun n => Real.sqrt (hsSquare (eval (M.assign n) (L j)))) atTop (𝓝 0) := by
  simpa using (M.limit j).sqrt

variable [Fintype J]

theorem HSModel.zero_price (M : HSModel F L) (ht : 0 < t) : best F L t = 0 := by
  have he : Tendsto (fun n => ∑ j, hsSquare (eval (M.assign n) (L j))) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun j _ => M.limit j))
  have h : t^2 * best F L t ≤ 0 := by
    apply ge_of_tendsto he
    exact Eventually.of_forall fun n => (mul_le_mul_of_nonneg_left
      ((best_le F L t (M.positive n)).trans (price_le L t (M.feasible n)))
      (sq_nonneg t)).trans (eval_hs_lower L t (M.positive n) (M.assign n))
  exact le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) (best_nonneg _ _ _)

theorem HSModel.limiting_eq (M : HSModel F L) : limiting F L = 0 := by
  refine le_antisymm (limiting_le fun _ ht => (M.zero_price ht).le) ?_
  exact (best_nonneg _ _ _).trans (best_le_limiting _ _ one_pos)

theorem small_assignment (h : limiting F L = 0) (ht : 0 < t) :
    ∃ d, 0 < d ∧ ∃ X : Table V d, Feasible F X ∧ (numerator L t X : ℝ)/d < t := by
  have hlt : best F L t < t := (best_le_limiting F L ht).trans_lt (by rwa [h])
  obtain ⟨_,⟨d,hd,rfl⟩,he⟩ := exists_lt_of_csInf_lt
    (show {x | ∃ d, 0 < d ∧ price F L d t = x}.Nonempty from ⟨_,1,one_pos,rfl⟩) hlt
  obtain ⟨X,hx,hX⟩ := price_attained F L d t
  exact ⟨d,hd,X,hx,hX.trans_lt he⟩

/-- The same sequence realizes every test. No diagonalization across
independently chosen assignments is necessary. -/
theorem limiting_iff_model (F : Coeff) (L : J → Expr V) :
    limiting F L = 0 ↔ Nonempty (HSModel F L) := by
  refine ⟨fun h => ?_,fun ⟨M⟩ => M.limiting_eq⟩
  obtain ⟨u,_,hp,hu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose d hd X hx he using fun n => small_assignment h (hp n)
  refine ⟨⟨d,hd,X,hx,fun j => ?_⟩⟩
  have hv : Tendsto (fun n => u n ^ 2 + weight (L j)^2 * u n) atTop (𝓝 0) := by
    simpa using (hu.pow 2).add (hu.const_mul (weight (L j)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun n => hs_nonneg _) (fun n => ?_)
  exact (eval_hs_upper L _ (hd n) (hx n) j).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (he n).le (sq_nonneg _)) _)

end BoundaryDomains.Program
