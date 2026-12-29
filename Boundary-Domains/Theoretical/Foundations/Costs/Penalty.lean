import Theoretical.Foundations.Costs.Spectral

/-! # The singular-value penalty and the trace-to-window estimate -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {d : ℕ} {E : V → V → Prop} {z : ℝ}

theorem violations_zero {P : Table V d} {F : Coeff} (hp : Fits F E z P) :
    violations E P z = 0 := by
  unfold violations
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => ?_
  split
  · exact badCount_zero (hp.edge u v ‹_›)
  · rfl

/-- Repair deletes at most one rank unit for each singular value strictly
above the window. All corrections live in the original order. -/
theorem spectral_repair (E : V → V → Prop) (P : Table V d) (hp : ∀ v, IsProjection (P v))
    (hz : 0 ≤ z) :
    ∃ Q : Table V d, Fits .complex E z Q ∧ (∀ v, P v * Q v = Q v) ∧
      totalRank P ≤ totalRank Q + violations E P z := by
  choose B hb hr using fun u v => spectral_cut (P u * P v) hz
  let C := fun u v => if E u v then B u v else 0
  have hc (u v) (e : E u v) : ‖P u * P v - C u v‖ ≤ z := by simpa [C,e] using hb u v
  obtain ⟨Q,hq,hs,ht⟩ := repair P hp C hc
  refine ⟨Q,hq,hs,ht.trans (Nat.add_le_add_left ?_ _)⟩
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  by_cases e : E u v
  · simpa [C,e] using hr u v
  · simp [C,e]

theorem spectral_penalty (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    IsGreatest {s : ℝ | ∃ P : Table V d, (∀ v, IsProjection (P v)) ∧
      score P - (violations E P z : ℝ) / d = s} (optimum .complex E d z) := by
  constructor
  · obtain ⟨P,hp,he⟩ := optimum_attained .complex E d hz
    exact ⟨P,hp.proj,by simp [violations_zero hp,he]⟩
  · rintro _ ⟨P,hp,rfl⟩
    obtain ⟨Q,hq,_,hl⟩ := spectral_repair E P hp hz
    apply le_trans _ hq.le_optimum
    rw [score,score,sub_le_iff_le_add,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg _)

theorem violations_trace (E : V → V → Prop) (P : Table V d) (hp : ∀ v, IsProjection (P v))
    (z : ℝ) : (violations E P z : ℝ) / d * z^2 ≤ traceError E P := by
  rw [traceError,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold violations
  simp only [Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  by_cases e : E u v
  · simp only [e,↓reduceIte]
    have h := badCount_trace (P u * P v) z
    rw [conjTranspose_mul,(hp u).hermitian,(hp v).hermitian, Matrix.mul_assoc,
      ← Matrix.mul_assoc (P u), (hp u).idem,trace_mul_comm,Matrix.mul_assoc,(hp v).idem] at h
    exact h
  · simp [e]

theorem trace_to_window (E : V → V → Prop) (P : Table V d) (hp : ∀ v, IsProjection (P v))
    (hz : 0 < z) :
    ∃ Q : Table V d, Fits .complex E z Q ∧ score P - traceError E P / z^2 ≤ score Q := by
  obtain ⟨Q,hq,_,hl⟩ := spectral_repair E P hp hz.le
  have ht := (le_div_iff₀ (pow_pos hz 2)).mpr (violations_trace E P hp z)
  refine ⟨Q,hq,(sub_le_sub_left ht _).trans ?_⟩
  rw [score,score,sub_le_iff_le_add,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg _)

end BoundaryDomains
