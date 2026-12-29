import Theoretical.Inverse.AlgebraicInput.SubstitutionProof
import Mathlib.Topology.Algebra.Polynomial

/-! # Soundness for the selected root and its entire sign interval -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Polynomial

variable {A : Data} {c : Test} {x y z : ℝ} {m k : ℕ}

theorem test_root (hx : Defines A x) (hc : accepts A c = true) :
    (c.l:ℝ) < c.m*x-c.k ∧ c.m*x-c.k < c.h ∧
      aeval (c.m*x-c.k) (poly c.q) = 0 ∧ 2 ≤ c.m*x-c.k ∧ c.m*x-c.k < 3 := by
  obtain ⟨_,_,hlh,hh,_,_,hl,hr,h₂,_⟩ := accepts_iff.mp hc
  obtain ⟨y,⟨h₁,h₃⟩,hy⟩ := intermediate_value_Icc hlh.le
    ((poly c.q).continuous_aeval.continuousOn) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl.le,hr.le⟩)
  have hy' := divisor_unique hx hc h₁ h₃ hy
  subst y
  refine ⟨h₁.lt_of_ne ?_,h₃.lt_of_ne ?_,hy,?_,h₃.trans_lt hh⟩
  · exact fun h => hl.ne ((congrArg (fun z => aeval z (poly c.q)) h).trans hy)
  · exact fun h => hr.ne (hy.symm.trans (congrArg (fun z => aeval z (poly c.q)) h))
  · rcases h₂ with he | ⟨le,ge,he⟩
    · exact he.trans h₁
    · exact (divisor_unique hx hc le ge he).le

theorem negative_left (hx : Defines A x) (hc : accepts A c = true)
    (hl : (c.l:ℝ) ≤ y) (hy : y < c.m*x-c.k) : aeval y (poly c.q) < 0 := by
  obtain ⟨_,hhigh,_⟩ := test_root hx hc
  obtain ⟨_,_,_,_,_,_,h₁,_⟩ := accepts_iff.mp hc
  by_contra! hz
  obtain ⟨z,⟨h₂,h₃⟩,he⟩ := intermediate_value_Icc hl
    ((poly c.q).continuous_aeval.continuousOn) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h₁.le,hz⟩)
  exact (h₃.trans_lt hy).ne (divisor_unique hx hc h₂ (h₃.trans (hy.trans hhigh).le) he)

theorem positive_right (hx : Defines A x) (hc : accepts A c = true)
    (hy : c.m*x-c.k ≤ y) (hh : y ≤ c.h) : 0 ≤ aeval y (poly c.q) := by
  obtain ⟨h₀,_,hroot,_⟩ := test_root hx hc
  obtain ⟨_,_,_,_,_,_,_,h₁,_⟩ := accepts_iff.mp hc
  rcases hy.eq_or_lt with rfl|hy
  · exact hroot.ge
  by_contra! hz
  obtain ⟨z,⟨h₂,h₃⟩,he⟩ := intermediate_value_Icc hh
    ((poly c.q).continuous_aeval.continuousOn) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hz.le,h₁.le⟩)
  exact (hy.trans_le h₂).ne' (divisor_unique hx hc ((h₀.trans hy).le.trans h₂) h₃ he)

theorem test_isolates (hx : Defines A x) (hc : accepts A c = true) :
    0 < c.m ∧ Program.Isolates (interval c) (c.m*x-c.k) ∧
      2 ≤ c.m*x-c.k ∧ c.m*x-c.k < 3 := by
  obtain ⟨hm,h₀,_,hh,_⟩ := accepts_iff.mp hc
  obtain ⟨hl,hr,_,ha,hb⟩ := test_root hx hc
  have hscale : (0:ℝ) < scale c.q := by exact_mod_cast scale_pos c.q
  refine ⟨hm,⟨?_,?_,⟨hl,hr⟩,?_,?_⟩,ha,hb⟩
  · change 0 < c.l
    exact_mod_cast h₀
  · change c.h ≤ 4
    exact_mod_cast (show (c.h:ℝ) ≤ 4 by linarith)
  · intro y h₁ h₂
    rw [interval_eval]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hscale) (negative_left hx hc h₁ h₂)
  · intro y h₁ h₂
    change y ≤ (c.h:ℝ) at h₂
    rw [interval_eval,← div_eq_inv_mul]
    exact ⟨div_nonneg (positive_right hx hc h₁ h₂) hscale.le,
      (div_le_one hscale).mpr ((le_abs_self _).trans
        (scaled_bound c.q (by linarith) (by linarith)))⟩

end BoundaryDomains.Isolator
