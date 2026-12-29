import Theoretical.Foundations.Packing.CyclePlane
import Statement.Foundations.Dedicated.ActiveSlot

/-! # The exact active probability on each pentagon edge -/

noncomputable section
namespace BoundaryDomains.Dedicated

open Matrix Real BoundaryDomains.Cycle
open scoped Matrix Classical

theorem oriented (u v : Vertex 2) : edges 2 u v → ¬ edges 2 v u := by
  rcases u with u|u <;> rcases v with v|v
  · rintro ⟨rfl,rfl⟩ ⟨h,_⟩
    exact (by decide : Fin.last 2 ≠ 0) h
  · intro h
    contradiction
  · intro _ h
    contradiction
  · intro h
    contradiction

theorem pentagon_trace {u v : Vertex 2} (h : edges 2 u v) :
    (plane 2 u * plane 2 v).trace.re = (jump 2)^2 := by
  let x := direction 2 u
  let y := direction 2 v
  have hd : |Real.cos (x-y)| = jump 2 := edge_angle h
  change ((ray x * (ray x)ᴴ) * (ray y * (ray y)ᴴ)).trace.re = _
  rw [Matrix.mul_assoc,trace_mul_comm (ray x),← Matrix.mul_assoc (ray x)ᴴ,
    Matrix.mul_assoc,ray_dot,ray_dot,show y-x = -(x-y) by ring,Real.cos_neg]
  rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,trace_smul,trace_one,
    Fintype.card_fin,Nat.cast_one,smul_eq_mul,smul_eq_mul,mul_one,← Complex.ofReal_mul,
    Complex.ofReal_re,← hd,sq_abs,sq]

theorem five_edges (c : ℝ) :
    (∑ v, ∑ u, if edges 2 u v then c else 0) = 5*c := by
  have sum_three (f : Fin (2+1) → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  simp only [Fintype.sum_sum_type,sum_three,Fin.sum_univ_two]
  simp only [edges,Fin.ext_iff,Fin.val_zero,Fin.val_last,Fin.val_castSucc,Fin.val_succ]
  norm_num
  ring

theorem fifth_cosine : (jump 2)^2 = (3 - Real.sqrt 5)/8 := by
  have h : step 2 = 2*(π/5) := by unfold step; push_cast; ring
  rw [← step_cos,h,Real.cos_two_mul,Real.cos_pi_div_five]
  have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have he : 2*((1+Real.sqrt 5)/4)^2-1 = (Real.sqrt 5-1)/4 := by nlinarith
  rw [he]
  nlinarith

theorem plane_reward :
    score (plane 2) - 2*traceError (edges 2) (plane 2) = 5*(1+Real.sqrt 5)/8 := by
  have he (u v : Vertex 2) :
      (if edges 2 u v then (plane 2 u * plane 2 v).trace.re else 0) =
      if edges 2 u v then (jump 2)^2 else 0 := by
    split
    · exact pentagon_trace ‹_›
    · rfl
  simp only [score,totalRank,plane_rank,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one,Vertex,Fintype.card_sum,Fintype.card_fin,traceError,he,
    five_edges,fifth_cosine]
  push_cast
  ring

end BoundaryDomains.Dedicated
