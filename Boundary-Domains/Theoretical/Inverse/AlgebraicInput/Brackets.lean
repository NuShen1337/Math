import Theoretical.Inverse.AlgebraicInput.RationalEvaluation

/-! # Rational endpoints and the exact zero branch -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Polynomial

variable {A : Data} {c : Test} {x y z : ℝ} {m k : ℕ}

theorem linear_identity (u : ℚ) (x : ℝ) :
    aeval x (poly (linear u).p) = x - u := by
  rw [aeval_poly]
  change (∑ i : Fin 2, ((if i.val = 0 then -u else 1 : ℚ):ℝ) * x^i.val) = _
  rw [Fin.sum_univ_two]
  simp
  ring

theorem linear_interior (u : ℚ) : Interior (linear u) u := by
  have hl : ((linear u).lo:ℝ) < u := by simp [linear]
  have hr : (u:ℝ) < (linear u).hi := by simp [linear]
  refine ⟨⟨⟨hl.le,hr.le⟩,by rw [linear_identity,sub_self],?_⟩,hl,hr⟩
  intro y _ _ hy
  exact sub_eq_zero.mp ((linear_identity _ _).symm.trans hy)

theorem bracket_interior (hx : Defines A x) : Interior (bracket A) x := by
  have he (u : ℚ) : atRat A.p u = 0 ↔ aeval (u:ℝ) (poly A.p) = 0 := by
    rw [← cast_at]
    norm_cast
  have hlo := hx.inside.1
  have hhi := hx.inside.2
  unfold bracket
  split
  · rename_i hl
    rw [← hx.unique _ le_rfl (hlo.trans hhi) ((he _).mp hl)]
    exact linear_interior _
  · rename_i hl
    split
    · rename_i hr
      rw [← hx.unique _ (hlo.trans hhi) le_rfl ((he _).mp hr)]
      exact linear_interior _
    · rename_i hr
      refine ⟨hx,hlo.lt_of_ne ?_,hhi.lt_of_ne ?_⟩
      · intro h
        exact hl ((he _).mpr (h.symm ▸ hx.root))
      · intro h
        exact hr ((he _).mpr (h ▸ hx.root))

theorem zero_iff (hx : Interior A x) : zeroTest A = true ↔ x = 0 := by
  rw [zeroTest,decide_eq_true_eq]
  constructor
  · rintro ⟨hl,hr,he⟩
    refine (hx.unique 0 (by exact_mod_cast hl.le) (by exact_mod_cast hr.le) ?_).symm
    have h := cast_at A.p 0
    rw [he,Rat.cast_zero] at h
    exact h.symm
  · rintro rfl
    refine ⟨by exact_mod_cast hx.left,by exact_mod_cast hx.right,?_⟩
    have h := cast_at A.p 0
    rw [Rat.cast_zero,hx.root] at h
    exact_mod_cast h

theorem represented_algebraic (hx : Interior A x) : IsAlgebraic ℚ x := by
  refine ⟨poly A.p,?_,hx.root⟩
  intro h
  have he := hx.unique _ (le_refl (A.lo:ℝ)) (hx.left.trans hx.right).le (by rw [h,map_zero])
  exact hx.left.ne he

end BoundaryDomains.Isolator
