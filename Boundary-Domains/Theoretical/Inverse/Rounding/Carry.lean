import Theoretical.Inverse.Rounding.RoundPair

/-! # Passing the unused fraction to the next coordinate -/

noncomputable section
namespace BoundaryDomains.Rounding

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {A B C D E : Square d} {x y t u : ℝ}

theorem fractional_step (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ (q : ℕ) (u : ℝ), q ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧ t+x = q+u ∧
      ∀ s : ℝ, 0 ≤ s → ⌈t+(x+s)⌉₊ = q + ⌈u+s⌉₊ := by
  by_cases h : t+x ≤ 1
  · refine ⟨0,t+x,by decide,by linarith,h,by simp,fun _ _ => ?_⟩
    rw [zero_add,add_assoc]
  · refine ⟨1,t+x-1,le_rfl,by linarith,by linarith,by push_cast; ring,fun s hs => ?_⟩
    rw [show t+(x+s) = t+x-1+s+1 by ring,Nat.ceil_add_one (by linarith),add_comm]

theorem push_effect (hA : Effect A) :
    (push d A).PosSemidef ∧ (1-head d-push d A).PosSemidef := by
  exact ⟨push_psd hA.1,by simpa only [map_sub,push_one] using push_psd hA.2⟩

theorem add_first {X : Square (d+1)} (hx : X.PosSemidef)
    (hs : (1-head d-X).PosSemidef) : Effect (head d+X) := by
  exact ⟨(head_psd _).add hx,by rwa [← sub_sub]⟩

theorem add_edge {X : Square (d+1)} {P : Square (d+2)}
    (hx : X.PosSemidef) (hs : (1-head d-X).PosSemidef)
    (hp : P.PosSemidef) (ht : (head (d+1)+push (d+1) (head d)-P).PosSemidef) :
    Effect (P+push (d+1) X) := by
  refine ⟨hp.add (push_psd hx),?_⟩
  have h := (push_psd hs).add ht
  rw [map_sub,map_sub,push_one] at h
  convert h using 1
  abel

theorem add_digit {q : ℕ} (h : q ≤ 1) (hA : Effect A) :
    Effect ((q:ℝ) • head d + push d A) ∧
      ((q:ℝ) • head d + push d A).rank ≤ q + A.rank := by
  refine ⟨⟨((head_psd d).smul (Nat.cast_nonneg (α := ℝ) q)).add (push_psd hA.1),?_⟩,?_⟩
  · have hq : (q:ℝ) ≤ 1 := by exact_mod_cast h
    have hc := ((head_psd d).smul (sub_nonneg.mpr hq)).add (push_effect hA).2
    rw [sub_smul,one_smul] at hc
    convert hc using 1
    abel
  · refine (rank_add_bound _ _).trans (Nat.add_le_add ?_ (push_rank _))
    rcases Nat.eq_zero_or_pos q with rfl|hq
    · simp
    · exact (scalar_rank d _).trans hq

theorem step_sum (x : Fin (d+2) → ℝ) {q : ℕ} {A B C D E : Square (d+1)}
    {P Q : Square (d+2)} (ht : t+x 0 = q+u)
    (hp : P+Q = (1+u) • head (d+1)+(1-u) • push (d+1) (head d))
    (hs : head d+A+B+C+D+E = 1+1+diagReal (fun i => x i.succ)+u • head d) :
    head (d+1)+push (d+1) C+push (d+1) D+
      (P+push (d+1) A)+(Q+push (d+1) B)+((q:ℝ) • head (d+1)+push (d+1) E) =
      1+1+diagReal x+t • head (d+1) := by
  have ha := congrArg (push (d+1)) hs
  simp only [map_add,map_smul,push_one] at ha
  rw [push_diag x]
  have hb := congrArg (fun s : ℝ => s • head (d+1)) ht
  simp only [add_smul] at hb
  rw [add_smul,sub_smul,one_smul,one_smul] at hp
  linear_combination (norm := abel) ha + hp - hb

end BoundaryDomains.Rounding
