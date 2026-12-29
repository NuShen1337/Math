import Theoretical.Bounds.WordControl.WordError

/-! # A product rank can change on a path of rank-one projections -/

noncomputable section
namespace BoundaryDomains.Bounds.Words

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 600000 in
/-- Two different lines stay distinct all along the path. Exactly at zero
the second line is orthogonal to the first one. -/
theorem moving_lines :
    ∃ (P : Block ℂ 2 2) (Q : ℝ → Block ℂ 2 2),
      IsProjection P ∧ P.rank = 1 ∧ Continuous Q ∧
      (∀ t, IsProjection (Q t) ∧ (Q t).rank = 1 ∧ Q t ≠ P) ∧
      P * Q 0 = 0 ∧ (P * Q 0).rank = 0 ∧
      (∀ t, t ≠ 0 → (P * Q t).rank = 1) ∧
      ¬ ContinuousAt (fun t => (P * Q t).rank) 0 := by
  let P : Block ℂ 2 2 := !![1,0;0,0]
  let Q (t : ℝ) : Block ℂ 2 2 :=
    ((1+(t:ℂ)^2)⁻¹ : ℂ) • !![(t:ℂ)^2,(t:ℂ);(t:ℂ),1]
  have hne (t : ℝ) : 1 + (t:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : (1:ℝ) + t^2 ≠ 0)
  have hp : IsProjection P := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [P,mul_apply,Fin.sum_univ_two]
  have hr : P.rank = 1 := by
    have h : (P.rank:ℂ) = 1 := by
      rw [← hp.trace_eq_rank]
      simp [P,trace,Fin.sum_univ_two]
    exact_mod_cast h
  have hz : P * Q 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,Q,mul_apply,Fin.sum_univ_two]
  have ht (t : ℝ) (h : t ≠ 0) : (P * Q t).rank = 1 := by
    let B : Block ℂ 2 2 := !![0,0;(1+(t:ℂ)^2)/t,0]
    have hu : (t:ℂ) ≠ 0 := by exact_mod_cast h
    have hb : (P * Q t) * B = P := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P,Q,B,mul_apply,Fin.sum_univ_two]
      field_simp [hne t]
    exact le_antisymm ((rank_mul_le_left _ _).trans_eq hr)
      (((congrArg Matrix.rank hb).trans hr).symm.trans_le (rank_mul_le_left _ _))
  refine ⟨P,Q,hp,hr,?_,?_,hz,by rw [hz,rank_zero],ht,?_⟩
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Q, Matrix.smul_apply, smul_eq_mul] <;>
      simp <;> fun_prop (disch := exact hne _)
  · intro t
    have hq : IsProjection (Q t) := by
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Q]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Q,mul_apply,Fin.sum_univ_two] <;>
          field_simp [hne t] <;> ring
    refine ⟨hq,?_,?_⟩
    · have h : ((Q t).rank:ℂ) = 1 := by
        rw [← hq.trace_eq_rank]
        simp [Q,trace,Fin.sum_univ_two]
        field_simp [hne t]
        ring
      exact_mod_cast h
    · intro he
      have h := congrArg (fun M : Block ℂ 2 2 => M 1 1) he
      simp [P,Q,hne t] at h
  · intro h
    have hh : Tendsto (fun t => (P * Q t).rank) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ContinuousWithinAt,hz,rank_zero] using h.continuousWithinAt (s := Set.Ioi 0)
    have h1 : Tendsto (fun t => (P * Q t).rank) (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t hu =>
        (ht t (ne_of_gt hu)).symm)
    exact Nat.zero_ne_one (tendsto_nhds_unique hh h1)

end BoundaryDomains.Bounds.Words
