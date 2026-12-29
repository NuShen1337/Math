import Theoretical.Inverse.AlgebraicInput.SubstitutionProof
import Theoretical.Inverse.Shared.RootSlope

/-! # Why some oriented divisor passes the rational checks -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Polynomial

variable {A : Data} {c : Test} {x y z : ℝ} {m k : ℕ}

theorem oriented_divisor (ha : IsAlgebraic ℚ y) {p : ℚ[X]} (hp : aeval y p = 0) :
    ∃ g r : ℚ[X], g*r = p ∧ aeval y g = 0 ∧ 0 < aeval y (derivative g) := by
  have h₀ := minpoly.aeval ℚ y
  have hd := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero h₀
  obtain ⟨r,hr⟩ := minpoly.dvd ℚ y hp
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨-minpoly ℚ y,-r,by rw [neg_mul_neg,hr],by simp [h₀],by simpa using h⟩
  · exact ⟨_,r,hr.symm,h₀,h⟩

theorem cut_points {u v : ℝ} {g : ℚ[X]} (h₁ : u < y) (h₂ : y < v)
    (hl : 2 ≤ y) (hr : y < 3) (h₀ : aeval y g = 0) (hd : 0 < aeval y (derivative g)) :
    ∃ l h : ℚ, (0:ℝ) < l ∧ (l:ℝ) < h ∧ (h:ℝ) < 3 ∧ u < l ∧ (h:ℝ) < v ∧
      aeval (l:ℝ) g < 0 ∧ 0 ≤ aeval (h:ℝ) g ∧ y < (h:ℝ) ∧
      ((2:ℝ) ≤ l ∨ ((l:ℝ) ≤ 2 ∧ (2:ℝ) ≤ h ∧ aeval (2:ℝ) g = 0)) := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (Program.signed_neighborhood g h₀ hd)
  let a : ℝ := if y = 2 then 0 else 2
  have ha : a < y := by unfold a; split <;> grind
  obtain ⟨l,hl₁,hl₂⟩ := exists_rat_btwn
    (show max u (max (y-δ) a) < y from max_lt h₁ (max_lt (by linarith) ha))
  obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn
    (show y < min v (min (y+δ) 3) from lt_min h₂ (lt_min (by linarith) hr))
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp hl₁
  obtain ⟨h₅,h₆⟩ := max_lt_iff.mp h₄
  obtain ⟨h₇,h₈⟩ := lt_min_iff.mp hr₂
  obtain ⟨h₉,h₁₀⟩ := lt_min_iff.mp h₈
  have hₗ := h (show dist (l:ℝ) y < δ by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have hᵣ := h (show dist (r:ℝ) y < δ by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  refine ⟨l,r,?_,hl₂.trans hr₁,h₁₀,h₃,h₇,hₗ.2.1 hl₂,hᵣ.2.2 hr₁.le,hr₁,?_⟩
  · exact lt_of_le_of_lt (by unfold a; split <;> norm_num) h₆
  · by_cases he : y = 2
    · subst y
      exact Or.inr ⟨hl₂.le,hr₁.le,h₀⟩
    · exact Or.inl (by simpa [a,he] using h₆.le)

theorem certificate_exists (hx : Interior A x) (hm : 0 < m) (hy : y = m*x-k)
    (hl : 2 ≤ y) (hr : y < 3) (ha : IsAlgebraic ℚ y) :
    ∃ c, accepts A c = true := by
  have hm' : (0:ℝ) < m := by positivity
  have h₁ : (m:ℝ)*A.lo-k < y := by
    rw [hy]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left hx.left hm') _
  have h₂ : y < (m:ℝ)*A.hi-k := by
    rw [hy]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left hx.right hm') _
  have hp : aeval y (substitute A m k) = 0 := hy.symm ▸ shifted_root hx.toDefines hm k
  obtain ⟨g,r,hg,h₀,hd⟩ := oriented_divisor ha hp
  obtain ⟨l,h,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hcut⟩ := cut_points h₁ h₂ hl hr h₀ hd
  have hh : 0 < aeval (h:ℝ) g := by
    refine h₉.lt_of_ne ?_
    intro he
    have hroot : aeval (h:ℝ) (substitute A m k) = 0 := by
      rw [← hg,map_mul,← he,zero_mul]
    exact h₁₀.ne' ((shifted_unique hx.toDefines hm (h₁.trans h₁₀) h₇ hroot).trans hy.symm)
  obtain ⟨q,rfl⟩ := coefs_cover g
  obtain ⟨w,rfl⟩ := coefs_cover r
  exact ⟨⟨m,k,l,h,q,w⟩,accepts_iff.mpr ⟨hm,h₃,h₄,h₅,h₆,h₇,h₈,hh,hcut,hg⟩⟩

end BoundaryDomains.Isolator
