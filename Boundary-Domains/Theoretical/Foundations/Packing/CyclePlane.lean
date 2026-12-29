import Statement.Foundations.Experiments.CycleData
import Theoretical.Foundations.Tables.Edge

/-! # The planar witness at the first jump of the odd cycle -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix Real
open scoped Matrix.Norms.L2Operator Real

variable {k : ℕ}

theorem ray_dot (x y : ℝ) :
    (ray x)ᴴ * ray y = (Real.cos (x-y) : ℂ) • (1 : Square 1) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [ray,Matrix.mul_apply,Fin.sum_univ_two,Real.cos_sub, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem ray_isometry (x : ℝ) : (ray x)ᴴ * ray x = 1 := by
  simp [ray_dot]

theorem ray_norm (x : ℝ) : ‖ray x‖ = 1 := by
  have he := l2_opNorm_conjTranspose_mul_self (ray x)
  rw [ray_isometry,norm_one] at he
  nlinarith [norm_nonneg (ray x)]

theorem plane_proj (v : Vertex k) : IsProjection (plane k v) := by
  unfold plane
  constructor
  · simp
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (ray _)ᴴ,ray_isometry,Matrix.one_mul]

theorem plane_rank (v : Vertex k) : (plane k v).rank = 1 := by
  have h := (plane_proj v).trace_eq_rank
  have ht : (plane k v).trace = 1 := by
    unfold plane
    rw [trace_mul_comm,ray_isometry,trace_one,Fintype.card_fin,Nat.cast_one]
  rw [ht] at h
  exact_mod_cast h.symm

theorem plane_real (v : Vertex k) (i j : Fin 2) :
    Coeff.real.admits (plane k v i j) := by
  simp [Coeff.admits,plane,Matrix.mul_apply,ray]
  split_ifs <;> simp

theorem plane_edge (v w : Vertex k) :
    ‖plane k v * plane k w‖ ≤ |Real.cos (direction k v-direction k w)| := by
  unfold plane
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (ray _)ᴴ,ray_dot]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [ray_norm,one_mul]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose,ray_norm,mul_one,norm_smul,norm_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs]

theorem jump_positive (k : ℕ) : 0 < jump k := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos,show 0 ≤ (k:ℝ)*π by positivity]

theorem step_cos (k : ℕ) : Real.cos (step k) = jump k := by
  have he : step k = π/2-π/(2*(2*(k:ℝ)+1)) := by
    unfold step
    field_simp
    ring
  rw [he,Real.cos_pi_div_two_sub,jump]

theorem edge_angle {v w : Vertex k} (h : edges k v w) :
    |Real.cos (direction k v-direction k w)| = jump k := by
  have hp := (jump_positive k).le
  rcases v with i|i <;> rcases w with j|j
  · obtain ⟨rfl,rfl⟩ := h
    have he : direction k (.inl 0)-direction k (.inl (Fin.last k)) =
        -((k:ℝ)*π-step k) := by
      simp only [direction,Fin.val_zero,Fin.val_last,Nat.cast_zero,step]
      field_simp
      ring
    rw [he,Real.cos_neg,Real.cos_nat_mul_pi_sub,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,one_mul,step_cos,abs_of_nonneg hp]
  · contradiction
  · rcases h with rfl|rfl
    · have he : direction k (.inr i)-direction k (.inl i.castSucc) = step k := by
        simp only [direction,Fin.val_castSucc]
        ring
      rw [he,step_cos,abs_of_nonneg hp]
    · have he : direction k (.inr i)-direction k (.inl i.succ) = -step k := by
        simp only [direction,Fin.val_succ,Nat.cast_add,Nat.cast_one]
        ring
      rw [he,Real.cos_neg,step_cos,abs_of_nonneg hp]
  · contradiction

theorem plane_fits {F : Coeff} (hF : F = .real ∨ F = .complex) (k : ℕ) :
    Fits F (edges k) (jump k) (plane k) := by
  refine ⟨plane_proj,?_,fun v w h => (plane_edge v w).trans (edge_angle h).le⟩
  rcases hF with rfl|rfl
  · exact plane_real
  · intro v i j
    exact True.intro

end BoundaryDomains.Cycle
