import Paper.Foundations.Costs.ResidualRead

/-! # Exact graph-to-equation conversion at the prescribed order -/

noncomputable section
namespace BoundaryDomains.Residual

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {F : Coeff} {d : ℕ} {z : ℝ}

theorem normalized (Q : Table V d) (l : ℕ) :
    score Q + (l:ℝ)/d = (↑(totalRank Q + l) : ℝ)/d := by
  rw [score,← add_div,Nat.cast_add]

theorem unitary_min (E : V → V → Prop) (whole : Bool) (hd : 0 < d)
    (hz : 0 ≤ z) (hz' : z < 1) (hw : if whole then z ≤ 1 else z ≤ 1/2)
    (hf : F = .complex ∨ z = 0) :
    IsLeast (prices F E whole d z) ((Fintype.card V:ℝ) - optimum F E d z) := by
  have hb : (↑(Fintype.card V*d) : ℝ)/d = Fintype.card V := by
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  constructor
  · obtain ⟨P,hp,he⟩ := optimum_attained F E d hz
    refine ⟨fun v => reflect (P v),fun v => reflect_unitary (hp.proj v),
      fun v => reflection_field (hp.coeff v),?_⟩
    have h := normalized P (loss E whole z (fun v => reflect (P v)))
    rw [reflected_loss E whole hz hz' hp,hb,he] at h
    exact eq_sub_of_add_eq' h
  · rintro _ ⟨U,hu,hc,rfl⟩
    obtain ⟨Q,hq,hr⟩ := read E whole hd hz hw hf hu hc
    have h : (Fintype.card V:ℝ) ≤ score Q + (loss E whole z U:ℝ)/d := by
      rw [normalized,← hb]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)
    linarith [hq.le_optimum]

theorem strict_program (F : Coeff) (E : V → V → Prop) (whole : Bool) (hd : 0 < d) :
    IsLeast (prices F E whole d 0) ((Fintype.card V:ℝ) - optimum F E d 0) :=
  unitary_min E whole hd le_rfl zero_lt_one (by cases whole <;> norm_num) (Or.inr rfl)

/-- Volume II, with I-p as vertex residual. -/
theorem same_threshold (E : V → V → Prop) (hd : 0 < d) (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    IsLeast (prices .complex E false d z)
      ((Fintype.card V:ℝ) - optimum .complex E d z) :=
  unitary_min E false hd hz (by linarith) hu (Or.inl rfl)

/-- Volume I, with I-U as vertex residual, including the saturated regime. -/
theorem unitary_cost (E : V → V → Prop) (hd : 0 < d) (hz : 0 ≤ z) :
    IsLeast (prices .complex E true d z)
      ((Fintype.card V:ℝ) - optimum .complex E d z) := by
  rcases lt_or_ge z 1 with h|h
  · exact unitary_min E true hd hz h h.le (Or.inl rfl)
  rw [all_one .complex E hd h,sub_self]
  constructor
  · refine ⟨fun _ => 1,fun _ => one_mem _,fun _ _ _ => trivial,?_⟩
    have he : corrected (1 : Square d) = 1 := by simp [corrected,half]
    have h₁ : badCount (1 : Square d) z = 0 :=
      badCount_zero ((projection_one d).norm_le_one.trans h)
    have h₀ : badCount (0 : Square d) z = 0 := badCount_zero (by simpa)
    simp [loss,he,vertex,h₁,h₀]
  · rintro _ ⟨_,_,_,rfl⟩
    positivity

end BoundaryDomains.Residual
