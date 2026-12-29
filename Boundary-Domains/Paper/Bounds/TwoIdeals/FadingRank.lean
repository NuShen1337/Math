import Paper.Bounds.TwoIdeals.RankInclusion

/-! # A vanishing scalar sequence with normalized rank one -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}
variable {A B : Family D}

theorem fading_rank (t : D.index → ℕ)
    (ht : Tendsto t (D.ω : Filter D.index) atTop) :
    ∃ A : Family D, TraceNull A ∧ ¬D.null A.val ∧
      (∀ i, (A.val i).rank = D.ord i) ∧
      Tendsto (fun i => ‖A.val i‖) (D.ω : Filter D.index) (𝓝 0) := by
  let f (i : D.index) : ℂ := ((t i : ℂ) + 1)⁻¹
  let X : D.Rows := fun i => f i • (1 : Square (D.ord i))
  have hm (i) : ‖X i‖ = 1 / ((t i:ℝ)+1) := by
    have : Nonempty (Fin (D.ord i)) := ⟨⟨0,D.pos i⟩⟩
    have hf : f i = (((t i:ℝ)+1)⁻¹ : ℝ) := by simp [f]
    unfold X
    rw [norm_smul,norm_one,mul_one,hf,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity),one_div]
  have hu (i) : ‖X i‖ ≤ 1 := by
    rw [hm,div_le_iff₀ (by positivity : (0:ℝ) < (t i:ℝ)+1),one_mul]
    simp
  let A : Family D := ⟨X,1,hu⟩
  have hn : Tendsto (fun i => ‖A.val i‖) (D.ω : Filter D.index) (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht).congr (fun i => (hm i).symm)
  have hr (i) : (A.val i).rank = D.ord i := by
    change (f i • (1 : Square (D.ord i))).rank = D.ord i
    have hf : f i ≠ 0 := by
      exact inv_ne_zero (by exact_mod_cast (by omega : t i + 1 ≠ 0))
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hf),rank_one,
      Fintype.card_fin]
  refine ⟨A,?_,?_,hr,hn⟩
  · have hz := hn.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => hs_nonneg _) (fun i => hs_op (D.pos i) le_rfl)
  · intro ha
    have hz : Tendsto (fun i : D.index => (1:ℝ)) (D.ω : Filter D.index) (𝓝 0) := by
      unfold Tower.null at ha
      exact ha.congr (fun i => by rw [hr,div_self (by exact_mod_cast (D.pos i).ne')])
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)

end BoundaryDomains.Bounds.TwoIdeals
