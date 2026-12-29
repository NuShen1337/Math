import Theoretical.Bounds.Reserve.BridgeSize

/-! # A single scale works for every soft tolerance -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem factor_pos (hp : 0 < p) (hh : 0 < h) (r : ℕ) : 0 < factor p r h := by
  have := reserve_pos hp
  unfold factor
  positivity

theorem factor_le (p r : ℕ) (h : ℝ) : factor p r h ≤ 1 :=
  min_le_left _ _

theorem factor_size (hp : 0 < p) (hh : 0 < h) (r : ℕ) :
    r * (h * factor p r h / 4) ≤ reserve p / 2 := by
  have hm : (0:ℝ) < max 1 (r : ℝ) := by positivity
  have hu := (le_div_iff₀ (mul_pos hh hm)).mp
    (show factor p r h ≤ _ from min_le_right 1 (2 * reserve p / (h * max 1 (r : ℝ))))
  have hf := factor_pos hp hh r
  nlinarith [mul_nonneg (mul_nonneg hf.le hh.le) (sub_nonneg.mpr (le_max_right (1:ℝ) (r:ℝ)))]

theorem rescale_ok (he : deltaOK G ε) (hc : 0 ≤ h) :
    deltaOK G (fun u v => h * ε u v) := by
  intro u v hv
  obtain ⟨hn,hs,hf⟩ := he _ _ hv
  exact ⟨mul_nonneg hc hn,congrArg (h * ·) hs,fun ht => by simp [hf ht]⟩

theorem scaled_budget (he : deltaOK G ε) (he' : ∀ u v, v ∈ G.adj u → ε u v ≤ 1)
    (hp : 0 < p) (hh : 0 < h) (hh' : h ≤ 1/2) (hr : ∀ u, (soft G u).card ≤ r) :
    budget G (fun u v => factor p r h * ε u v) ε h p := by
  have hf := factor_pos hp hh r
  constructor
  · intro u v hv
    rw [← mul_assoc]
    have hb : h * factor p r h ≤ 2 := by nlinarith [factor_le p r h]
    exact mul_le_mul_of_nonneg_right hb (he u v hv).1
  · intro u
    apply le_trans _ (factor_size hp hh r)
    have hk : ((soft G u).card:ℝ) ≤ r := by exact_mod_cast hr u
    apply le_trans _ (mul_le_mul_of_nonneg_right hk (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v hv
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hf.le (he' _ _ (mem_filter.mp hv).1)) hh.le) (by norm_num)

end BoundaryDomains.Bounds.Bridge
